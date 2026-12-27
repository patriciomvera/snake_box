import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 123709622509721)) (leaf 58384761)) (.fork (.fork (leaf 4563499) (leaf 935920755438411884356153589818)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4407703) (leaf 138004616012003)) (leaf 445388595929)) (.fork (leaf 55794309) (leaf 87421577486363)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 132505178595473)) (leaf 50467438656)) (.fork (.fork (leaf 54532587) (leaf 1143923699357457876775989264462)) (leaf 65428391780451))) (.fork (.fork (.fork (leaf 4456887) (leaf 141304224555201)) (leaf 464315605771)) (.fork (leaf 57072417) (leaf 102814740275227))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 9 19 7 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 125909316427875)) (leaf 42951385169)) (.fork (.fork (leaf 53746059) (leaf 1059748007188411278803332268172)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4424105) (leaf 140200686117039)) (leaf 457066963705)) (.fork (leaf 56351433) (leaf 96218744414255)))) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 136903761928345)) (leaf 434381398715)) (.fork (.fork (leaf 55089711) (leaf 1218209169838954549289179250796)) (leaf 69827109511271))) (.fork (.fork (.fork (leaf 4506025) (leaf 822053844696854088489839919116)) (leaf 470893077275)) (.fork (leaf 58039191) (leaf 113811198713999))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨⟨(monoC true 13 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 124805644050563)) (leaf 41206341687)) (.fork (.fork (leaf 53008689) (leaf 1010224359954776731096469012504)) (leaf 44535120453641))) (.fork (.fork (.fork (leaf 4407759) (leaf 139104933028021)) (leaf 453979579121)) (.fork (leaf 56122029) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 132507191861423)) (leaf 52615184480)) (.fork (.fork (leaf 54860307) (leaf 1188490447982663666200514658400)) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4473321) (leaf 668530540958528860065840054278)) (leaf 466329117457)) (.fork (leaf 57465681) (leaf 106115288703129))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 130303738617901)) (leaf 46843117578)) (.fork (.fork (leaf 54155709) (leaf 1119166712108040132263515553860)) (leaf 62127843434569))) (.fork (.fork (.fork (leaf 4440501) (leaf 140204578857083)) (leaf 460288582399)) (.fork (leaf 56695539) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 138001260109979)) (leaf 442166977231)) (.fork (.fork (leaf 55450203) (leaf 1252872095844639916863203786938)) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4522497) (leaf 846815668756404478836625424406)) (leaf 475457037097)) (.fork (leaf 58384705) (leaf 120406926319643))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩,⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 123710025162959)) (leaf 38655893521)) (.fork (.fork (leaf 5021748) (leaf 990414902064898750246514917392)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4407727) (leaf 139103322218709)) (leaf 452368769771)) (.fork (leaf 55958169) (leaf 95115071037483)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 132506789159081)) (leaf 51407077454)) (.fork (.fork (leaf 54696447) (leaf 1143928535577249675705230868622)) (leaf 66527500755017))) (.fork (.fork (.fork (leaf 4473219) (leaf 141304224768237)) (leaf 464852542219)) (.fork (leaf 57252663) (leaf 105015105675311))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 71] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 128108474425541)) (leaf 45099130993)) (.fork (.fork (leaf 53942691) (leaf 1084509830362490931464203714614)) (leaf 57729796874249))) (.fork (.fork (.fork (leaf 4424177) (leaf 140204577906811)) (leaf 458677773053)) (.fork (leaf 56515293) (leaf 98416693764227)))) (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 136905372803241)) (leaf 437468783299)) (.fork (.fork (leaf 55269957) (leaf 1228113899115955198962762645616)) (leaf 70927023824991))) (.fork (.fork (.fork (leaf 4522399) (leaf 831958574084535202057401466896)) (leaf 473711993635)) (.fork (leaf 58383297) (leaf 118209782161559))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 18 37 7 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨⟨(monoC true 14 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 124807791796355)) (leaf 42414448713)) (.fork (.fork (leaf 53401953) (leaf 1025081454921766890906921844766)) (leaf 48933703852041))) (.fork (.fork (.fork (leaf 4407799) (leaf 139105067163771)) (leaf 455456154355)) (.fork (leaf 56187573) (leaf 96214716899371)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 133606435217507)) (leaf 53823291506)) (.fork (.fork (leaf 55024167) (leaf 1188499817268455153417690808416)) (leaf 69825364418639))) (.fork (.fork (.fork (leaf 4489697) (leaf 767577834835439091427274276902)) (leaf 467805692693)) (.fork (leaf 57826173) (leaf 107211712913411))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 131403384938543)) (leaf 48453926946)) (.fork (.fork (leaf 54352341) (leaf 1129066605497276867736515969096)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4440557) (leaf 141303419248833)) (leaf 461765157637)) (.fork (leaf 56875785) (leaf 101716972740661)))) (.fork (.fork (.fork (.fork (leaf 4342093) (leaf 138003542139035)) (leaf 443777786579)) (.fork (leaf 55630449) (leaf 85221748859011))) (.fork (.fork (.fork (leaf 4538849) (leaf 911196409186092210183895384112)) (leaf 478410187567)) (.fork (leaf 58384725) (leaf 122609976598727))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 123710025097375)) (leaf 38118957065)) (.fork (.fork (leaf 5014110) (leaf 980510172086854270676569718796)) (leaf 35736342732817))) (.fork (.fork (.fork (leaf 4407711) (leaf 138005018534011)) (leaf 451026428647)) (.fork (leaf 55827081) (leaf 89620063739907)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 132506252353737)) (leaf 51004375112)) (.fork (.fork (leaf 54663675) (leaf 1143928535577249675704961974350)) (leaf 66524816023605))) (.fork (.fork (.fork (leaf 4456929) (leaf 141304224751841)) (leaf 464584073995)) (.fork (leaf 57105189) (leaf 103915996749877))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 127008827564131)) (leaf 43891023967)) (.fork (.fork (leaf 53778831) (leaf 1079557465668652625655670014100)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4424129) (leaf 140202833862863)) (leaf 457335431929)) (.fork (leaf 56482521) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 136904298930329)) (leaf 435992208065)) (.fork (.fork (leaf 55237185) (leaf 1228109365533442170262822191216)) (leaf 70926889525313))) (.fork (.fork (.fork (leaf 4506097) (leaf 822053845287203943693542785036)) (leaf 472235418401)) (.fork (leaf 58203051) (leaf 117110136316053))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 3 7 3 (by decide +kernel))⟩,⟨⟨(monoC true 14 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 124806046703747)) (leaf 41877512257)) (.fork (.fork (leaf 53205321) (leaf 1010224360840251973481320742936)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4407779) (leaf 139105066770555)) (leaf 454248047345)) (.fork (leaf 56154801) (leaf 96211495673895)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 133605898084451)) (leaf 53286355050)) (.fork (.fork (leaf 54893079) (leaf 1188499817268455151218130681952)) (leaf 69823216672815))) (.fork (.fork (.fork (leaf 4489627) (leaf 742796666782183246296282071052)) (leaf 467537224469)) (.fork (leaf 57645927) (leaf 106115691307167))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 130307766132963)) (leaf 47380054034)) (.fork (.fork (leaf 54319569) (leaf 1124119076801860423673539772486)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4440541) (leaf 141302345441489)) (leaf 461496689413)) (.fork (leaf 56728311) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 138001528610971)) (leaf 443509318355)) (.fork (.fork (leaf 55597677) (leaf 1267728283084220674326203465856)) (leaf 85218258296859))) (.fork (.fork (.fork (leaf 4538769) (leaf 886434585716887172541300916262)) (leaf 476933612333)) (.fork (leaf 58384717) (leaf 120409073868827))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 124801751244899)) (leaf 39729766433)) (.fork (.fork (leaf 5218508) (leaf 1005271996146404660473263865878)) (leaf 43435743043599))) (.fork (.fork (.fork (leaf 4407751) (leaf 139104396091565)) (leaf 452637237995)) (.fork (leaf 55990941) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 132506789388489)) (leaf 51944013910)) (.fork (.fork (leaf 54729219) (leaf 1178586625400023222798062420060)) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 4473257) (leaf 141304358904033)) (leaf 466060649233)) (.fork (leaf 57285435) (leaf 105015642808479))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 129207851573347)) (leaf 46173003905)) (.fork (.fork (leaf 54122937) (leaf 1109271653573446052925511303232)) (leaf 61029942616163))) (.fork (.fork (.fork (leaf 4440461) (leaf 140204578660475)) (leaf 460020114175)) (.fork (leaf 56548065) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 137997233135739)) (leaf 441898509007)) (.fork (.fork (leaf 55417431) (leaf 1242968575382764907675556429942)) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4522465) (leaf 831958574674898568059919335440)) (leaf 473980461859)) (.fork (leaf 58384687) (leaf 119311441666201))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(endC h 22 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 124808194449539)) (leaf 42686259806)) (.fork (.fork (leaf 53582199) (leaf 1049828770395719859609753681960)) (leaf 51129505521691))) (.fork (.fork (.fork (leaf 4424077) (leaf 139105067229307)) (leaf 455724622579)) (.fork (leaf 56318661) (leaf 96218475782191)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 135804115935383)) (leaf 54494462076)) (.fork (.fork (leaf 55056939) (leaf 1198399711211152762293703704676)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4497955) (leaf 812149115899509319876720771140)) (leaf 470624609051)) (.fork (leaf 58006419) (leaf 107213323526147))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 131404458745903)) (leaf 49796268086)) (.fork (.fork (leaf 54499815) (leaf 1129071441495734758279360872520)) (leaf 65427854876711))) (.fork (.fork (.fork (leaf 4456849) (leaf 141303956250849)) (leaf 463107498759)) (.fork (leaf 56908557) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 138004481400955)) (leaf 445120127705)) (.fork (leaf 55761537) (leaf 85222285795459))) (.fork (.fork (.fork (leaf 4555201) (leaf 931005867408065628105368862776)) (leaf 11545476112387)) (.fork (leaf 58384743) (leaf 123709085573265))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(endC h 50 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 123709890961617)) (leaf 58399683)) (.fork (.fork (leaf 4972718) (leaf 955748349207967563039883952259)) (leaf 33538661785629))) (.fork (.fork (.fork (leaf 4407707) (leaf 138005018271867)) (leaf 450892194535)) (.fork (leaf 55810695) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 132506252353681)) (leaf 50601672770)) (.fork (.fork (leaf 54548973) (leaf 1143928535060736335292688089166)) (leaf 66524279136309))) (.fork (.fork (.fork (leaf 4456897) (leaf 141304224686305)) (leaf 464449839883)) (.fork (leaf 57088803) (leaf 102815008776219))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 125909316690019)) (leaf 43488321625)) (.fork (.fork (leaf 53762445) (leaf 1064700371882249584611865968782)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4424109) (leaf 140202833862815)) (leaf 457201197817)) (.fork (leaf 56367819) (leaf 97318524477487)))) (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 136903762026649)) (leaf 435857973953)) (.fork (.fork (leaf 55220799) (leaf 1223161534459014884902752075886)) (leaf 69827243532351))) (.fork (.fork (.fork (leaf 4506063) (leaf 822053845287203942044074016780)) (leaf 472101184289)) (.fork (leaf 58186665) (leaf 113811198828687))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 124805778268291)) (leaf 41743278143)) (.fork (.fork (leaf 53188935) (leaf 1010224360840251973481186525208)) (leaf 44535523156041))) (.fork (.fork (.fork (leaf 4407767) (leaf 139105066262651)) (leaf 454113813233)) (.fork (leaf 56138415) (leaf 96210421899303)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 133605897822307)) (leaf 52883652708)) (.fork (.fork (leaf 54876693) (leaf 1188499817268446144018875940960)) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4489617) (leaf 713101823203226734181224742928)) (leaf 467402990357)) (.fork (leaf 57629541) (leaf 106115557138605))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 130303738880045)) (leaf 47245819920)) (.fork (.fork (leaf 54303183) (leaf 1124119076506712518494186946630)) (leaf 62127843434573))) (.fork (.fork (.fork (leaf 4440517) (leaf 140204713140347)) (leaf 461362455301)) (.fork (leaf 56711925) (leaf 99517816021045)))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 138001394393243)) (leaf 443375084243)) (.fork (.fork (leaf 55581291) (leaf 1257824460501553204927940493436)) (leaf 80823433846787))) (.fork (.fork (.fork (leaf 4530727) (leaf 866625127531766708720460480542)) (leaf 476799378221)) (.fork (leaf 58384713) (leaf 120407194820635))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 20 41 5 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨⟨(monoC true 16 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 124801482793059)) (leaf 39058595863)) (.fork (.fork (leaf 5021876) (leaf 990414902064898750246649135120)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4407735) (leaf 139104127590573)) (leaf 452503003883)) (.fork (leaf 55974555) (leaf 95119231787051)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 132506789388457)) (leaf 51809779796)) (.fork (.fork (leaf 54712833) (leaf 1163737994057491022556762914902)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4473241) (leaf 141304358772929)) (leaf 465926415121)) (.fork (leaf 57269049) (leaf 105015105871919))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,(incC true 23 47 6 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 129207851311203)) (leaf 45501833335)) (.fork (.fork (leaf 53959077) (leaf 1109252612881106658073752371264)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4432411) (leaf 140204578398331)) (leaf 458812007165)) (.fork (leaf 56531679) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 4292897) (leaf 136905372803273)) (leaf 437603017411)) (.fork (.fork (leaf 55401045) (leaf 1228113899115955198964373258352)) (leaf 70927023825015))) (.fork (.fork (.fork (leaf 4522433) (leaf 831958574674898568059785117712)) (leaf 473846227747)) (.fork (leaf 58384685) (leaf 119311307448473))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 124807926014083)) (leaf 42548682827)) (.fork (.fork (leaf 53565813) (leaf 1044890913106860332580175134758)) (leaf 48934106603593))) (.fork (.fork (.fork (leaf 4407803) (leaf 139105067180253)) (leaf 455590388467)) (.fork (leaf 56302275) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 134702322327605)) (leaf 54225993848)) (.fork (.fork (leaf 55040553) (leaf 1193447346517305449837751713954)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4489713) (leaf 792339658304644129070137147440)) (leaf 470490374939)) (.fork (leaf 57842559) (leaf 107212249784323))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 20 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 131403384971311)) (leaf 48856629288)) (.fork (.fork (leaf 54483429) (leaf 1129071441200555326253214793800)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4440573) (leaf 141303419347177)) (leaf 462973264647)) (.fork (leaf 56892171) (leaf 101716973658265)))) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 138003676356763)) (leaf 444985893593)) (.fork (leaf 55646835) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4555177) (leaf 911196409186092210184163819568)) (leaf 7147429601283)) (.fork (leaf 58384727) (leaf 123709085524113))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨(monoC true 16 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(endC h 42 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 123710025162911)) (leaf 38521659407)) (.fork (.fork (leaf 5014111) (leaf 990405230067978467210733617168)) (leaf 35737953558581))) (.fork (.fork (.fork (leaf 4407719) (leaf 139100905971885)) (leaf 451160662759)) (.fork (leaf 55941783) (leaf 94018647187587)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 132506252353743)) (leaf 51272843340)) (.fork (.fork (leaf 54680061) (leaf 1143928535577249675705230409806)) (leaf 66526426882133))) (.fork (.fork (.fork (leaf 4465183) (leaf 141304224751857)) (leaf 464718308107)) (.fork (leaf 57236277) (leaf 105014032031895))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 128108474212521)) (leaf 44562194537)) (.fork (.fork (leaf 53926305) (leaf 1084492905179650891422031331382)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4424161) (leaf 140203773255855)) (leaf 458543538941)) (.fork (leaf 56498907) (leaf 97318524526761)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 136904835899561)) (leaf 437334549187)) (.fork (.fork (leaf 55253571) (leaf 1228113899115946189564484649072)) (leaf 70927023808577))) (.fork (.fork (.fork (leaf 4522393) (leaf 827006209981051255601953816590)) (leaf 472369652513)) (.fork (leaf 58219437) (leaf 118208171548823))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 18 37 6 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 124806583574659)) (leaf 42280214599)) (.fork (.fork (leaf 53385567) (leaf 1015176725534081272640691126410)) (leaf 48933166964745))) (.fork (.fork (.fork (leaf 4407791) (leaf 139105067032699)) (leaf 454382281457)) (.fork (leaf 56171187) (leaf 96214716899343)))) (.fork (.fork (.fork (.fork (leaf 4243787) (leaf 133606032564323)) (leaf 53689057392)) (.fork (.fork (leaf 54909465) (leaf 1188499817268455153417153937504)) (leaf 69823350956079))) (.fork (.fork (.fork (leaf 4489665) (leaf 747749031476021552104815771662)) (leaf 467671458581)) (.fork (leaf 57662313) (leaf 106115691372719))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 8 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 131403384741935)) (leaf 48185458718)) (.fork (.fork (leaf 54335955) (leaf 1124119076801887445271303995462)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4440549) (leaf 141302345490649)) (leaf 461630923525)) (.fork (leaf 56859399) (leaf 100617059377319)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 138003407790235)) (leaf 443643552467)) (.fork (.fork (leaf 55614063) (leaf 1267728283084220674327277207680)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4538825) (leaf 911196408632676376074215096368)) (leaf 478275953455)) (.fork (leaf 58384719) (leaf 122606218076311))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 23 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩,⟨(endC h 38 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 124802288115811)) (leaf 40132468775)) (.fork (.fork (leaf 52822711) (leaf 1010214688548219814063071363096)) (leaf 44532435656713))) (.fork (.fork (.fork (leaf 4407755) (leaf 139104664461493)) (leaf 452771472107)) (.fork (leaf 56007327) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 132507057823917)) (leaf 52212482138)) (.fork (.fork (leaf 54843921) (leaf 1178595087880760525202285363292)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4473289) (leaf 653673446877058986333161201670)) (leaf 466194883345)) (.fork (leaf 57449295) (leaf 106114751783085))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 129207986053219)) (leaf 46574649350)) (.fork (.fork (leaf 54139323) (leaf 1119161876109595754168954421316)) (leaf 62127843418185))) (.fork (.fork (.fork (leaf 4440493) (leaf 140204578791547)) (leaf 460154348287)) (.fork (leaf 56679153) (leaf 99516876496949)))) (.fork (.fork (.fork (.fork (leaf 4292945) (leaf 138001260044443)) (leaf 442032743119)) (.fork (.fork (leaf 55433817) (leaf 1247920940039696207939779362936)) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4522489) (leaf 841863304062557166928214392852)) (leaf 475322802985)) (.fork (leaf 58384695) (leaf 120406926254107))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 125906229502117)) (leaf 42817151055)) (.fork (.fork (leaf 53598585) (leaf 1049843277800734667185862017064)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4424081) (leaf 140200551768223)) (leaf 455858856691)) (.fork (leaf 56335047) (leaf 96218744217647)))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 136901614280857)) (leaf 54628696190)) (.fork (.fork (leaf 55073325) (leaf 1208304440340565946931072008296)) (leaf 69826975162455))) (.fork (.fork (.fork (leaf 4506001) (leaf 817101480593356630685620125706)) (leaf 470758843163)) (.fork (leaf 58022805) (leaf 111610833232003))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 132505178546321)) (leaf 50064736314)) (.fork (.fork (leaf 54516201) (leaf 1134023806189555049689116655690)) (leaf 65427854876743))) (.fork (.fork (.fork (leaf 4456873) (leaf 141303956250857)) (leaf 463241732871)) (.fork (leaf 56924943) (leaf 102814740209691)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 138004481663099)) (leaf 445254361817)) (.fork (leaf 55777923) (leaf 87421577420827))) (.fork (.fork (.fork (leaf 4555249) (leaf 931005867666333557035696324664)) (leaf 18143082831881)) (.fork (leaf 58384753) (leaf 123709622395033))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 123709622509721)) (leaf 58384761)) (.fork (.fork (leaf 4563499) (leaf 935920755438411884356153589818)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4407703) (leaf 138004616012003)) (leaf 445388595929)) (.fork (leaf 55794309) (leaf 87421577486363)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 132505178595473)) (leaf 50467438656)) (.fork (.fork (leaf 54532587) (leaf 1143923699357457876775989264462)) (leaf 65428391780451))) (.fork (.fork (.fork (leaf 4456887) (leaf 141304224555201)) (leaf 464315605771)) (.fork (leaf 57072417) (leaf 102814740275227))))) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 125909316427875)) (leaf 42951385169)) (.fork (.fork (leaf 53746059) (leaf 1059748007188411278803332268172)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4424105) (leaf 140200686117039)) (leaf 457066963705)) (.fork (leaf 56351433) (leaf 96218744414255)))) (.fork (.fork (.fork (.fork (leaf 4260169) (leaf 136903761928345)) (leaf 434381398715)) (.fork (.fork (leaf 55089711) (leaf 1218209169838954549289179250796)) (leaf 69827109511271))) (.fork (.fork (.fork (leaf 4506025) (leaf 822053844696854088489839919116)) (leaf 470893077275)) (.fork (leaf 58039191) (leaf 113811198713999)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 124805644050563)) (leaf 41206341687)) (.fork (.fork (leaf 53008689) (leaf 1010224359954776731096469012504)) (leaf 44535120453641))) (.fork (.fork (.fork (leaf 4407759) (leaf 139104933028021)) (leaf 453979579121)) (.fork (leaf 56122029) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 132507191861423)) (leaf 52615184480)) (.fork (.fork (leaf 54860307) (leaf 1188490447982663666200514658400)) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4473321) (leaf 668530540958528860065840054278)) (leaf 466329117457)) (.fork (leaf 57465681) (leaf 106115288703129))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 130303738617901)) (leaf 46843117578)) (.fork (.fork (leaf 54155709) (leaf 1119166712108040132263515553860)) (leaf 62127843434569))) (.fork (.fork (.fork (leaf 4440501) (leaf 140204578857083)) (leaf 460288582399)) (.fork (leaf 56695539) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 138001260109979)) (leaf 442166977231)) (.fork (.fork (leaf 55450203) (leaf 1252872095844639916863203786938)) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4522497) (leaf 846815668756404478836625424406)) (leaf 475457037097)) (.fork (leaf 58384705) (leaf 120406926319643))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 123710025162959)) (leaf 38655893521)) (.fork (.fork (leaf 5021748) (leaf 990414902064898750246514917392)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4407727) (leaf 139103322218709)) (leaf 452368769771)) (.fork (leaf 55958169) (leaf 95115071037483)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 132506789159081)) (leaf 51407077454)) (.fork (.fork (leaf 54696447) (leaf 1143928535577249675705230868622)) (leaf 66527500755017))) (.fork (.fork (.fork (leaf 4473219) (leaf 141304224768237)) (leaf 464852542219)) (.fork (leaf 57252663) (leaf 105015105675311))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 128108474425541)) (leaf 45099130993)) (.fork (.fork (leaf 53942691) (leaf 1084509830362490931464203714614)) (leaf 57729796874249))) (.fork (.fork (.fork (leaf 4424177) (leaf 140204577906811)) (leaf 458677773053)) (.fork (leaf 56515293) (leaf 98416693764227)))) (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 136905372803241)) (leaf 437468783299)) (.fork (.fork (leaf 55269957) (leaf 1228113899115955198962762645616)) (leaf 70927023824991))) (.fork (.fork (.fork (leaf 4522399) (leaf 831958574084535202057401466896)) (leaf 473711993635)) (.fork (leaf 58383297) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 124807791796355)) (leaf 42414448713)) (.fork (.fork (leaf 53401953) (leaf 1025081454921766890906921844766)) (leaf 48933703852041))) (.fork (.fork (.fork (leaf 4407799) (leaf 139105067163771)) (leaf 455456154355)) (.fork (leaf 56187573) (leaf 96214716899371)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 133606435217507)) (leaf 53823291506)) (.fork (.fork (leaf 55024167) (leaf 1188499817268455153417690808416)) (leaf 69825364418639))) (.fork (.fork (.fork (leaf 4489697) (leaf 767577834835439091427274276902)) (leaf 467805692693)) (.fork (leaf 57826173) (leaf 107211712913411))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 131403384938543)) (leaf 48453926946)) (.fork (.fork (leaf 54352341) (leaf 1129066605497276867736515969096)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4440557) (leaf 141303419248833)) (leaf 461765157637)) (.fork (leaf 56875785) (leaf 101716972740661)))) (.fork (.fork (.fork (.fork (leaf 4342093) (leaf 138003542139035)) (leaf 443777786579)) (.fork (leaf 55630449) (leaf 85221748859011))) (.fork (.fork (.fork (leaf 4538849) (leaf 911196409186092210183895384112)) (leaf 478410187567)) (.fork (leaf 58384725) (leaf 122609976598727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 123710025097375)) (leaf 38118957065)) (.fork (.fork (leaf 5014110) (leaf 980510172086854270676569718796)) (leaf 35736342732817))) (.fork (.fork (.fork (leaf 4407711) (leaf 138005018534011)) (leaf 451026428647)) (.fork (leaf 55827081) (leaf 89620063739907)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 132506252353737)) (leaf 51004375112)) (.fork (.fork (leaf 54663675) (leaf 1143928535577249675704961974350)) (leaf 66524816023605))) (.fork (.fork (.fork (leaf 4456929) (leaf 141304224751841)) (leaf 464584073995)) (.fork (leaf 57105189) (leaf 103915996749877))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 127008827564131)) (leaf 43891023967)) (.fork (.fork (leaf 53778831) (leaf 1079557465668652625655670014100)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4424129) (leaf 140202833862863)) (leaf 457335431929)) (.fork (leaf 56482521) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 136904298930329)) (leaf 435992208065)) (.fork (.fork (leaf 55237185) (leaf 1228109365533442170262822191216)) (leaf 70926889525313))) (.fork (.fork (.fork (leaf 4506097) (leaf 822053845287203943693542785036)) (leaf 472235418401)) (.fork (leaf 58203051) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 124806046703747)) (leaf 41877512257)) (.fork (.fork (leaf 53205321) (leaf 1010224360840251973481320742936)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4407779) (leaf 139105066770555)) (leaf 454248047345)) (.fork (leaf 56154801) (leaf 96211495673895)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 133605898084451)) (leaf 53286355050)) (.fork (.fork (leaf 54893079) (leaf 1188499817268455151218130681952)) (leaf 69823216672815))) (.fork (.fork (.fork (leaf 4489627) (leaf 742796666782183246296282071052)) (leaf 467537224469)) (.fork (leaf 57645927) (leaf 106115691307167))))) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 130307766132963)) (leaf 47380054034)) (.fork (.fork (leaf 54319569) (leaf 1124119076801860423673539772486)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4440541) (leaf 141302345441489)) (leaf 461496689413)) (.fork (leaf 56728311) (leaf 100615985504407)))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 138001528610971)) (leaf 443509318355)) (.fork (.fork (leaf 55597677) (leaf 1267728283084220674326203465856)) (leaf 85218258296859))) (.fork (.fork (.fork (leaf 4538769) (leaf 886434585716887172541300916262)) (leaf 476933612333)) (.fork (leaf 58384717) (leaf 120409073868827))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 124801751244899)) (leaf 39729766433)) (.fork (.fork (leaf 5218508) (leaf 1005271996146404660473263865878)) (leaf 43435743043599))) (.fork (.fork (.fork (leaf 4407751) (leaf 139104396091565)) (leaf 452637237995)) (.fork (leaf 55990941) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 132506789388489)) (leaf 51944013910)) (.fork (.fork (leaf 54729219) (leaf 1178586625400023222798062420060)) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 4473257) (leaf 141304358904033)) (leaf 466060649233)) (.fork (leaf 57285435) (leaf 105015642808479))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 129207851573347)) (leaf 46173003905)) (.fork (.fork (leaf 54122937) (leaf 1109271653573446052925511303232)) (leaf 61029942616163))) (.fork (.fork (.fork (leaf 4440461) (leaf 140204578660475)) (leaf 460020114175)) (.fork (leaf 56548065) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 137997233135739)) (leaf 441898509007)) (.fork (.fork (leaf 55417431) (leaf 1242968575382764907675556429942)) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4522465) (leaf 831958574674898568059919335440)) (leaf 473980461859)) (.fork (leaf 58384687) (leaf 119311441666201)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 124808194449539)) (leaf 42686259806)) (.fork (.fork (leaf 53582199) (leaf 1049828770395719859609753681960)) (leaf 51129505521691))) (.fork (.fork (.fork (leaf 4424077) (leaf 139105067229307)) (leaf 455724622579)) (.fork (leaf 56318661) (leaf 96218475782191)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 135804115935383)) (leaf 54494462076)) (.fork (.fork (leaf 55056939) (leaf 1198399711211152762293703704676)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4497955) (leaf 812149115899509319876720771140)) (leaf 470624609051)) (.fork (leaf 58006419) (leaf 107213323526147))))) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 131404458745903)) (leaf 49796268086)) (.fork (.fork (leaf 54499815) (leaf 1129071441495734758279360872520)) (leaf 65427854876711))) (.fork (.fork (.fork (leaf 4456849) (leaf 141303956250849)) (leaf 463107498759)) (.fork (leaf 56908557) (leaf 101717107974297)))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 138004481400955)) (leaf 445120127705)) (.fork (leaf 55761537) (leaf 85222285795459))) (.fork (.fork (.fork (leaf 4555201) (leaf 931005867408065628105368862776)) (leaf 11545476112387)) (.fork (leaf 58384743) (leaf 123709085573265))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 123709890961617)) (leaf 58399683)) (.fork (.fork (leaf 4972718) (leaf 955748349207967563039883952259)) (leaf 33538661785629))) (.fork (.fork (.fork (leaf 4407707) (leaf 138005018271867)) (leaf 450892194535)) (.fork (leaf 55810695) (leaf 89619526868995)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 132506252353681)) (leaf 50601672770)) (.fork (.fork (leaf 54548973) (leaf 1143928535060736335292688089166)) (leaf 66524279136309))) (.fork (.fork (.fork (leaf 4456897) (leaf 141304224686305)) (leaf 464449839883)) (.fork (leaf 57088803) (leaf 102815008776219))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 125909316690019)) (leaf 43488321625)) (.fork (.fork (leaf 53762445) (leaf 1064700371882249584611865968782)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4424109) (leaf 140202833862815)) (leaf 457201197817)) (.fork (leaf 56367819) (leaf 97318524477487)))) (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 136903762026649)) (leaf 435857973953)) (.fork (.fork (leaf 55220799) (leaf 1223161534459014884902752075886)) (leaf 69827243532351))) (.fork (.fork (.fork (leaf 4506063) (leaf 822053845287203942044074016780)) (leaf 472101184289)) (.fork (leaf 58186665) (leaf 113811198828687)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 124805778268291)) (leaf 41743278143)) (.fork (.fork (leaf 53188935) (leaf 1010224360840251973481186525208)) (leaf 44535523156041))) (.fork (.fork (.fork (leaf 4407767) (leaf 139105066262651)) (leaf 454113813233)) (.fork (leaf 56138415) (leaf 96210421899303)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 133605897822307)) (leaf 52883652708)) (.fork (.fork (leaf 54876693) (leaf 1188499817268446144018875940960)) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4489617) (leaf 713101823203226734181224742928)) (leaf 467402990357)) (.fork (leaf 57629541) (leaf 106115557138605))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 130303738880045)) (leaf 47245819920)) (.fork (.fork (leaf 54303183) (leaf 1124119076506712518494186946630)) (leaf 62127843434573))) (.fork (.fork (.fork (leaf 4440517) (leaf 140204713140347)) (leaf 461362455301)) (.fork (leaf 56711925) (leaf 99517816021045)))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 138001394393243)) (leaf 443375084243)) (.fork (.fork (leaf 55581291) (leaf 1257824460501553204927940493436)) (leaf 80823433846787))) (.fork (.fork (.fork (leaf 4530727) (leaf 866625127531766708720460480542)) (leaf 476799378221)) (.fork (leaf 58384713) (leaf 120407194820635))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 124801482793059)) (leaf 39058595863)) (.fork (.fork (leaf 5021876) (leaf 990414902064898750246649135120)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4407735) (leaf 139104127590573)) (leaf 452503003883)) (.fork (leaf 55974555) (leaf 95119231787051)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 132506789388457)) (leaf 51809779796)) (.fork (.fork (leaf 54712833) (leaf 1163737994057491022556762914902)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4473241) (leaf 141304358772929)) (leaf 465926415121)) (.fork (leaf 57269049) (leaf 105015105871919))))) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 129207851311203)) (leaf 45501833335)) (.fork (.fork (leaf 53959077) (leaf 1109252612881106658073752371264)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4432411) (leaf 140204578398331)) (leaf 458812007165)) (.fork (leaf 56531679) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 4292897) (leaf 136905372803273)) (leaf 437603017411)) (.fork (.fork (leaf 55401045) (leaf 1228113899115955198964373258352)) (leaf 70927023825015))) (.fork (.fork (.fork (leaf 4522433) (leaf 831958574674898568059785117712)) (leaf 473846227747)) (.fork (leaf 58384685) (leaf 119311307448473)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 124807926014083)) (leaf 42548682827)) (.fork (.fork (leaf 53565813) (leaf 1044890913106860332580175134758)) (leaf 48934106603593))) (.fork (.fork (.fork (leaf 4407803) (leaf 139105067180253)) (leaf 455590388467)) (.fork (leaf 56302275) (leaf 96217938927759)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 134702322327605)) (leaf 54225993848)) (.fork (.fork (leaf 55040553) (leaf 1193447346517305449837751713954)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4489713) (leaf 792339658304644129070137147440)) (leaf 470490374939)) (.fork (leaf 57842559) (leaf 107212249784323))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 131403384971311)) (leaf 48856629288)) (.fork (.fork (leaf 54483429) (leaf 1129071441200555326253214793800)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4440573) (leaf 141303419347177)) (leaf 462973264647)) (.fork (leaf 56892171) (leaf 101716973658265)))) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 138003676356763)) (leaf 444985893593)) (.fork (leaf 55646835) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4555177) (leaf 911196409186092210184163819568)) (leaf 7147429601283)) (.fork (leaf 58384727) (leaf 123709085524113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 123710025162911)) (leaf 38521659407)) (.fork (.fork (leaf 5014111) (leaf 990405230067978467210733617168)) (leaf 35737953558581))) (.fork (.fork (.fork (leaf 4407719) (leaf 139100905971885)) (leaf 451160662759)) (.fork (leaf 55941783) (leaf 94018647187587)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 132506252353743)) (leaf 51272843340)) (.fork (.fork (leaf 54680061) (leaf 1143928535577249675705230409806)) (leaf 66526426882133))) (.fork (.fork (.fork (leaf 4465183) (leaf 141304224751857)) (leaf 464718308107)) (.fork (leaf 57236277) (leaf 105014032031895))))) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 128108474212521)) (leaf 44562194537)) (.fork (.fork (leaf 53926305) (leaf 1084492905179650891422031331382)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4424161) (leaf 140203773255855)) (leaf 458543538941)) (.fork (leaf 56498907) (leaf 97318524526761)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 136904835899561)) (leaf 437334549187)) (.fork (.fork (leaf 55253571) (leaf 1228113899115946189564484649072)) (leaf 70927023808577))) (.fork (.fork (.fork (leaf 4522393) (leaf 827006209981051255601953816590)) (leaf 472369652513)) (.fork (leaf 58219437) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 124806583574659)) (leaf 42280214599)) (.fork (.fork (leaf 53385567) (leaf 1015176725534081272640691126410)) (leaf 48933166964745))) (.fork (.fork (.fork (leaf 4407791) (leaf 139105067032699)) (leaf 454382281457)) (.fork (leaf 56171187) (leaf 96214716899343)))) (.fork (.fork (.fork (.fork (leaf 4243787) (leaf 133606032564323)) (leaf 53689057392)) (.fork (.fork (leaf 54909465) (leaf 1188499817268455153417153937504)) (leaf 69823350956079))) (.fork (.fork (.fork (leaf 4489665) (leaf 747749031476021552104815771662)) (leaf 467671458581)) (.fork (leaf 57662313) (leaf 106115691372719))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 131403384741935)) (leaf 48185458718)) (.fork (.fork (leaf 54335955) (leaf 1124119076801887445271303995462)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4440549) (leaf 141302345490649)) (leaf 461630923525)) (.fork (leaf 56859399) (leaf 100617059377319)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 138003407790235)) (leaf 443643552467)) (.fork (.fork (leaf 55614063) (leaf 1267728283084220674327277207680)) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4538825) (leaf 911196408632676376074215096368)) (leaf 478275953455)) (.fork (leaf 58384719) (leaf 122606218076311))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 124802288115811)) (leaf 40132468775)) (.fork (.fork (leaf 52822711) (leaf 1010214688548219814063071363096)) (leaf 44532435656713))) (.fork (.fork (.fork (leaf 4407755) (leaf 139104664461493)) (leaf 452771472107)) (.fork (leaf 56007327) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 132507057823917)) (leaf 52212482138)) (.fork (.fork (leaf 54843921) (leaf 1178595087880760525202285363292)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4473289) (leaf 653673446877058986333161201670)) (leaf 466194883345)) (.fork (leaf 57449295) (leaf 106114751783085))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 129207986053219)) (leaf 46574649350)) (.fork (.fork (leaf 54139323) (leaf 1119161876109595754168954421316)) (leaf 62127843418185))) (.fork (.fork (.fork (leaf 4440493) (leaf 140204578791547)) (leaf 460154348287)) (.fork (leaf 56679153) (leaf 99516876496949)))) (.fork (.fork (.fork (.fork (leaf 4292945) (leaf 138001260044443)) (leaf 442032743119)) (.fork (.fork (leaf 55433817) (leaf 1247920940039696207939779362936)) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4522489) (leaf 841863304062557166928214392852)) (leaf 475322802985)) (.fork (leaf 58384695) (leaf 120406926254107)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 125906229502117)) (leaf 42817151055)) (.fork (.fork (leaf 53598585) (leaf 1049843277800734667185862017064)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4424081) (leaf 140200551768223)) (leaf 455858856691)) (.fork (leaf 56335047) (leaf 96218744217647)))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 136901614280857)) (leaf 54628696190)) (.fork (.fork (leaf 55073325) (leaf 1208304440340565946931072008296)) (leaf 69826975162455))) (.fork (.fork (.fork (leaf 4506001) (leaf 817101480593356630685620125706)) (leaf 470758843163)) (.fork (leaf 58022805) (leaf 111610833232003))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 132505178546321)) (leaf 50064736314)) (.fork (.fork (leaf 54516201) (leaf 1134023806189555049689116655690)) (leaf 65427854876743))) (.fork (.fork (.fork (leaf 4456873) (leaf 141303956250857)) (leaf 463241732871)) (.fork (leaf 56924943) (leaf 102814740209691)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 138004481663099)) (leaf 445254361817)) (.fork (leaf 55777923) (leaf 87421577420827))) (.fork (.fork (.fork (leaf 4555249) (leaf 931005867666333557035696324664)) (leaf 18143082831881)) (.fork (leaf 58384753) (leaf 123709622395033))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x8141068579043a040c04e80a10146029c282851d0a3e0edc1d0820f044e08f4290835d0862132424d84f509ca0c44110824507fe154a2c3c0010016002400a8003001e001c009800506da0bec1848375063a103400b801d003e0434102820d0af20874081858704ba12a4251849f069e15fc27284e30122038c18a80ab01e6092426f80a101d20f8c02180570a3a14640298067076e0f9c105804900c608f412684cf09e60cec191831909e1163e000800b00120054003801306e2102c2068589093a12c422a845308ae11642c382430472094c12a81df04ee076c09b81d7027e0b840a481cd02a60b640ae81bd051a0b1c0b781ab053a06840c1819703191626000800b0006003c1b6836f045e08cc0878589023a048c2c68235025609bc0928237023e0dfc135823104ca09822c6c0010016002400a8003001e001c009837106ea102c206840f0b120474091838107820fc41c283db046e08fc1278239048609bc13b8137027e05240a9815d051a05bc14e8183031a065c0d081ab058e06f42c582550b1a096424e84b108ae161c12981df05b2076c0e681d705c1163601f820303ce078417681d70b01162e0048015000e004c205840f093212bc22c842f0b0e096412981df05b20bac0e681d503a11626000800b06da0dbc1178233021e0444131811904d2099411a826106e608c22c3c009002a00fc10181e505ea0be412e846d04bd1606000800b0006003c003801300220db41ba840b002e007c086822f0466043c102820d0af2042c10e810305c207340e281bf0b020dec1be83f107b60dcc127824304620b2413081ad04ca068c08c8199023a063c091818504de0a7c13b8171026e0a3c09f815f029205540a9814b02ba0504146827f02de08ec14e83b1074e0eec0c182a50a1e063415580e7032e091c07981a101c206ac28f82c7037a070c16c81cb04a60b7c0ea82e705d6160c0ef81f503d207922c0c0010016002400a8003001e001c009836d06de0dd4205822f0466043c0888263007e080c11a8269023a048c1378277026e04fc0a4815302ba0a340b7858104a60b640de858504620984132826b023e04941388279027205040a5815502be0a3c0b88179030606340cb81a1035606cc16381bb049e0b5c24b84ad03960b7c0ea82eb03be079417a82f904ba11b412f45858002002c001800f06ea0fbc1ec824f04860b1c14e81ab030606840cb818c8b03002c001800f000e004c0088375002e043401f8205040615e4085821d0206108c20f8243053a060c0c68197034206ac2c0837706f20e1c1ef83ef049e0b2416381ad037a0b440d181c304a2066415881cb031e0aac16f8185054a091c0ea82e7053e0bac0b881df051e079417a815f03d20be40aa81f50296050413f823b074e0eec2c1851f014202fc05580c7012202bc2c2825d090e122c29045858002002400a8003000a0bec184831d021a00c42bc821d020611b41a7825f09ca138c11083150492129c25285468b070004001800505f60c2418e844b084e095c1228337065e13922c0c0010016002400a800f06da00341178233021e00fc10182310a060984064826501ba09ac06a811f0a2e049424b84ad04e209e409c8141029605540af828f02e20a7c0c2818f0332068c0d681b5037a070c0e582df03aa0bac0ef81e505ea0be412e846d04bd15f6000800b00120054001800f000e004c008836d06de0bec1ba840b081a005c086800d045e08cc08782050af2042c10e810308e611f41e083bf07ea11bc12a82350462093c1708261039a09940e2826b037e047c1648125035a09c40d18279033204e40c78141030a052c0aa815f02ce05bc0bb8181031606540cf81a90afa094c211841f0486140c14f807f02e202ac0b4809d0142028c0b0850502ae05340a1828104760e9c1dd8521086a147a2bdc0010016000c007800700260db41b7840b081a08bc119810f0822104c20a842108560f741c1838504a609541218231046a0b8413081cd04ca0b6413581bd023e06d409281ad0256068c0978199026a063c09e8185028e0a7c0a8817102b615ec1e1857d046e06a4138819f0262065409b818b027e06040a4829b02a605b40b2815c8af7000400a8003001e001400882fb06120dd418e8017003e0434018800d007e081410682030af2042c10e8103047e0a3c145815f02da055414d814b030205040c58195033e06a42bd83f3049e0b1c16281ab03760b3c0d082d704a2065c15781cb031a0aa416f8183048e075414e82eb02de077c14681e505ea05740f482f902a607d40a4813f04fa08ec1d383bb0a3a028405f80cd0156031c06e8091015a02bc06c85050afe09742438521099210c424d84e509c6088418a8557080a09222bfc00100120054001800505f60c2418e802d021a00c42bc821d020611b41a7825f09ca138c2518221062a086c12484a707c6151a2bdc011002e0434102857902160874081823704e204c409b827f027e08ec0a483a70776054c28e815d014215ec05580828afb002400a8003001e0dd401f8203092a12ac1fa824f058a06ec16b81cb05be075417581df03ca0bd417c825d08da097a2bdc009002a003c01f8203047e145c1468497095a05bc14e8183031a065c0d081ab036606ec16b81cb05be075417581df03ca0bd417c825d08da097a2bcc1070209) (ReplayFast.packedGroup 4 0x634155828f0142065c123815f034205540d5814b058e05040de827f038608ec0e583a707760b7c28f81d505ce0bac2c181df03ea07a40f245878002002c00480150006004c002801105f60c2418e801f021a00c4006803f041a080c0f385790212042c10e83010606040c16b82d9039606f416782df058e09440ea82e703560af417581a103be0bc40cb82af03ca0bd40c682a903d20be40c182a3048e07ac0f781f303ea07ec0fe820102f20a740b88243051e106c20e815f050e05540a5814104fe08ec1d883a70776161c259848704be0d6c2bf80ab0122164405f80cd01c2031c06e80f3015a02bc06c80db01ce14142c984d509ca138c1c58221062a148412484c9093610142ab45938002001c009800500220c242128017003e04340188033006e08141068579043a040c21883370a42095c21d84c30ad611a42248569044e096c122844704420d84124832109ea137418f8223047a0ed428a4591800e004c0028425002e00840868037040a15e4084810b043a040c28e851f076e10e4107839d044e08f41aa835d09ea164419b825708d2112412d824506860c5c26c83ab09f91646000800305f60c2418e803109ca138c11083150a8609222bfc001002a000c0038013000a004417d8309063a109400b801f004204340188037001a)) (q (ReplayFast.packedGroup 3 0x2c1b8803f0406079c0f08579046e0bb40eb857b047215f42c0823e8b1b002c0048015001e001c009800d0b1a15e423f847d085a10ac28b850301aa037406445798002002c001800f000e004c1b88375081a103c01f820303ce07842c4837f07860fcc11f824f0b1e096417681d70af608e413b8137027e05240a9815d051a05bc0bb8181031606540cf81a9058a06ec2bc8255085a162c12181bd053a0b1c0c181ab031a06840cb45798016001c00980110816005c086800d040a15e4085821d0206163417081cd038a06fc16481ad034606640c781850b0e094c211841f0486140c14e829f00fe060c15281710156) (ReplayFast.packedGroup 2 0x2002c0048015000e004c1b8840d081e00fc10181e703c216242c7825905da15e40eb82550af611f42c5858d047208fc0de858504ee05bc09b828d027e05740a981488b1f002400a8003001e0dd42428483049e163c11f45798002)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x1000000000001201004000000081000000040401810261010260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000001201004000000081000000040401810261010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x102c206840f002e04340068239007e081410181e703c215e4085821d0206162c13a8135027a051c0a8815b03ca0bd40f482f90b2a07b40fa81ff0b22164c127825904aa0bb40eb82e1039a07140df82c9035a068c0cc818f0b3a167c11f828b051a05b40ae817502a605fc0a4813f026e09f413b823b07620e9c1dd85a104ba12cc243825f06b6168c121829b030215f40c682ab032e091c0d084e5035610c419b82c7037a0b440e182d904a2072c12982df091e0b9c12b844b0986147c05f80cd018e037405980b70176036c2ae85730ace1224222852e8afb000400180070026001400882fb06120c2c17f830f063a0c142058017003e08e4102820d0b1609d40c182a3053a0914149857d04820c7c1aa84d70712139412382a9032e06840d582c7037a0b4416c825104a61304213852d0a3e035c06e80cc8b4700040058003000e004c002801106da0dbc17d830905fe0c3c18e83050816005c0868037001a08bc11c810f040a15e410e81030b1609d421183d907b6094c118823505b209840de8115058e09a40d5811d0342048c0cb826f031a08dc2d18177052615f4120831f06aa0f5426b858f07160e2406180d709ca031c06e8247015a02bc06682a70a0a147c0ca8521044e067c24684f70352095c16282e703760b7c0e582d68b470004001800500220bec184830b061e0c7400b820503020a8c0c582a9048a0654123819f09ca06a42188337058a06ec16782d704a2072c16f82e704ae112422284c30a3e159c06680dd01b516860048015000e004c182840b08da124c12f85a104820a4c0bb81810b46091c15582a90306065c14e81a1048606ac21182c704a60b640de45a38002000c00282fb06120c3c18e834f09c91686000800b001e001c009801105f6109400b810d001a08142bc810b043a040c1e984a10b1e029406180d70156031c06e8095015a02bc05c80cd0a3e14741d085a10ab610d429083770a091686000800b0006001c009800500220bec184830b061e0c74205800d08460f64129850505b214840de8431058e13942b081ab048e11240d08245032e0aa4150459f8012005424a84ab04ba11b412f459d8002002c00180070026001400882fb06120c2c187831d060a102c00b801f021a0814106857902160874081859902de0a540bb824103020f441e983cf031606540cf81a9058a06ec2ce829d0486106420d842304a60b6416b81bd059e072c163825105be06ac17381a1032e063415482a3048e091427283ff069e0cdc12e825709821114296853901ae0374067459d8002000c0038013000a004417d830906160c3c18e83050816007c1068183054a06341558245032e091c0d084e5035610c41a78337058e09740de82d103860b6412881cb04a6130416f852d05ce03ac12b80f3088a113407285668b33000c007800700260dd4205840d081e00fc10181e703c205e40c1818d032e06840d5859903be079417a82f90b2a16442c9824f04b2095416382ed037a075c17081cd038a0b640df82530592108c0d6824303460a7c0cc818f030916660ed859903ae06142bf818f039a06640e281a3037e16040d64597860a08e42bc810b0b1609d41e883bd0776090411d827d027e05240a9815d0b360a542cb81df03b616640eb81850afe063c0e68199038a068c0df85810359165e0038013081a103c01f820303ce07840f282f50b2e0be40df85910b26071412c8255039a0bb40eb82e08b37000c007823902ce0a340af823f02aa0f0c0a58237028209bc13f82768b3305e414f8183048606342bd8197037606840d981aa8b2f000400480150006003c002801105f60c2417f830f06ea0c7401f820303ca0bd40f482f903da07d42ca824f059206b40d18199031e06140bd82970b2e0974259849504be08fc1ad828d051e0a541438179047a060c18f83550556135c123838909c9165e0008009002a000c00282fb06120c3c18e846d04be12ac11f828d052a05e40c182ab048e0d3c27245958012005424b84ad04ba11b412f45938012005424c84af04ba11b412f45918012005424e84b104ba11b412f458f80220c1400f820d0af2042c1e9852a8b1b001c009840b081a103c0ed81d70afe073416c8253085e115c12a825905be0bac0ea458b8002002c001800f06da0dbc117810f0252048c08e858b0462098408a811704d2046c11a8121070209b411b458b8002002c001800f06de08bc087811102260dfc1b98237046a09b41338121023515f60088017021a08142bc810b043a040c09a827d027a08ec0a383b1074e05440ad857d050a035c11e80dd076e033428e458980160054001800f06ea0c1400f800d041a11d41fa852b049e029416280ab037601fc2bd85028b0f000c007823902ca0a2c0ae823f02a60f0c0a48237027e09bc09b82768b0b05dc14e818104860aa42bd8197037606840d981aa8b07002400a80070026103c0ec82eb03ba09640f184b105ee097a2c0c009002a000c007800700260dd4206840f036a0b240de824f0386121423f81cb04b2095417581d505bd15fe0038013081a103c0e882e103aa0954175845904b115f60088305003e0434106857902160874081828b051a0a4c1428241047a0f4c1e783d70a5515ee0038013081610342078423085a1154129825504b20b5c17581cb03aa0b7a2bcc1070209) (ReplayFast.packedGroup 5 0x11bc2c78589014a030c06b81a90156031c06e819f00fe02b405780b9019a065428185050a42147c0c58423086215841508449048916860bb85a1030206a40c5819f03291666000800b00120054001800f000e004c008836d06de0c2c182840b081a103c00b800d045e08e408782050af2042c2cc81710b22077c0ed81d70afe07340e281bf0b0206b40d18199031e165c242847f07e20fbc1f983f504b2095411a8231046e08fc1758261051e075408a815f05be09a40aa81cb023a052c091814104de09dc09b827f027e08ec0a483b102a60574146816f052a05dc1208181031606540cf81a9036206e42c2818d032e06840d581b3037615ec16b82430a06094c14e807f054a02ac12280a1084e147a2c2c0010006001c00982fb06120c2c187831d081616440ef818305460a742c282450486091c211857b04a60b3416a825103920b740e982e505d2168c0ee84e503c607d40f482f705e616522d1c0050022005c102859708620cdc12b8449088a12e428f8567019a037406d45a18b22077c2c681bd058e0b140d581bb034215ec0cb8243031a060c14e458d8b22077c0e1858d0395166e000800b0006003c1b6836f045e043c146859b047e048c1e083bf023a08d41188269022a09822cbc0010016000c007836d06de0c141178239021e15e4085858b04ea16641e883bb0b2e090411d8123052a09f408e813f0292054c0ae828d047e0f041df8235046209a408a82608b3b002400a800700260044182840d081e08e42bc810b0b1609d409a813d028e05440ad85990b22077c24e8499092e1254243825904aa08fc175828b03aa05b416f8175039605fc0e18189037a064c163819d0356069c0d082c3032e06340c1859f0b3a0f441dd824104760a5413e828d027e05740a981488b3f0044182810d047215e410e81030b1609d42cc83cf074e090411d829504fa0a3409f815d02a605222cec0010016005400780070026004417d830b060a102c00b801f021a003411c8205041a15e4085821d0206162c13a859d04a60b5c0dd82cd058a09440d4819f032a062c0c082a102ee0a6c122816f0526090c1ff828d04820f641ed815d0982054c2968149014a030c06b80fd027e02ac06380dd020209f404180ad015e032c06680f90476145c282851507620fdc28e85590742126c290459d800e004c008830b060a005c00f8239040a08342bc810b0b1609d4211841f04860a6c14e8181054605bc149818b048a0a34120819502ba067c0a981a902920b1409f82cf04fa094411d84c1084e14b428f80d701ba03322c8c00100120054001800f000e004c002801105f60c241878375063a)) (q (ReplayFast.packedGroup 4 0x102c00b801f0472081410685790216165c2c6858702da0ec42c4815d02a6052409f813704ee15ec121829b03020a8c2c8818b048a094c0ca842f08ae109c0cf851f0352028406682c501560374167809b01ae0944296852b099611d42b845878002002c001800f06da0dbc1178239021e162c13a8135027a051c0a8815b0516161c11f812307820efc08e8235046209a408a82608b23000400480150006001c00982fb06120c2c187831d081a16440ef858d03020a8c0c582a9048a0654123819f03520b140dd82cf05ae09440e581cf03a6163c2d184e503ea07a42c9825505be07540ec858303ba11b4179825c8b27001c009840f08b2096417481dd03c60bcc17b85928b1f001c009840d081e16440ef81db05ca0b9c17582df04b2116412a457b8002002c0038013000a00441b6836f05f60c2c00b810d001a08bc11c810f040a15e410e81030b1609d409a813d028e05440ad859103be165c211842d07b20f6c2bd8231046a06ec13082c5022a06a4134819f023a0654091818b0b0e09bc0b6823702ea0f54150858f048a030c06b80c701ba02b405780b9019a141428f851d08920e8429084310ac11626000800b00120054001800f000e004c002801105f60c2c00b800d040a16440ef859702ca0a340b6823f02ea11d423e83c1077e) (ReplayFast.packedGroup 2 0x3001e00441ba8305021a15e410e81030b0e162c1e7859f048208fc14983f50b42093a2c5c003001e00441ba8305047215e4085858b04ea16340de85870b32093c2ce82c70b4206ac0b78293034209040cb83d3031a165c11d827d0b3604fc0ae81530291165e00a800f000e004c008830b060a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x1000000000041201004000000081000000040401810661020260 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000041201004000000081000000040401810661020260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83710015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x800000020 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800000020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x31c06e858701ae10c429584d50b0a084c2bf82468b03000400580150006003c002801106da0dbc1828383070a0f7400f810d045e08c411a8243021e098408a8269023a048c106857902160874081847308ea0f0c2c08237035209bc0cf812f032a04d40c5813d0302051c14d815102b6058c0b58291053209040bf83d1079e0a9c29582470186161406384310b0d160e000800b002a000c007800500220db41b7830507060e141ee801f021a08bc11882350486043c130811504d20474091820d0af2042c10e81030b06091c2c28431069e163c11f847308ea0f0c2c08237035209bc0cf812f032a04d40c5813d0302051c14d815102da056c0b28163050a0a4411e8241077a0f3c2c3852b018e030a2c7c0010016000c0078007002600441b6836f06ea102c206840f07060e141ee84210856114c086822f046208d4121825304aa09640878261022a09a408e8123025204b4099813b028a053c0ac803f0406079c0f082ed03ae0b840e682d9037a06d40d681a30332063c0c2829f02e215e4085821d02060a24147858b0b1e04bc137823707e6093c16381ab0342065c0c68183053a16340a88147027a09ec11d83a7077616222c6c011060a04342bc821d0206056c2c6828b0b120a4c1e782408b1f0004005800700260044182840b081a103c1ee84210856114c086824304a6095412c803f0406079c0f082ed03ae0b840e682d9037a06d40d681a30332063c0c2829f0af208740818135027a051c0a8858d0b120f3c1d3824104760a5413e828d027e05740a981488b1b0004005800700260c14205840d081e0f74210842b08a6090c129825504b200fc10181e703c20bb40eb82e1039a0b640de81b5035a068c0cc818f030a0a7c2bc810b07a20ef4120823d052a0a34142458b8002002c001800f000e004c008836d06de0dd4182840b081a103c1c1838507ba10842158453045e08c411a824304a6095412c810f04c20454134811d024600fc101857902160f4c243824104ba0a4417a829b03be0604175818b03aa065416f819f039606a416b81bb03660b140d5824f03420fcc0cb8237031a09bc0c1812f053a04d4149813d0516051c0ad81508b130004005800700260db41b78305081610342078383070a0f742088413084210ac2298017021a08bc11882350486094c12a8259021e098408a8269023a048c094812d007e081410181e703c20bb40eb82e1039a0b640de81b5035a068c0cc818f030a0a7c2bc821d0206161c06380bf0182030c28e823b04f604f40a381510b12162c146829504820f541eb8237047a09bc143812f02a609f40a4813e8b170004005836d06de0e0c1c2810d045e08c411a810f04c20454134811d024615e410e810302ba0a140a9823d02920f3409f823704fa04bc13745898002002c003801306da0dbc182840b081a103c1c1838507ba104c20b84210856114c00f822f046208d4121825304aa09640878261022a09a408e8123007e083410181e703c20bb40eb82e1039a0b640de81b5035a068c0cc818f030a0a7c2958241052a0a340ae828502a608f40a48527027e0ed413e8237025e09ba2c3c0010016004c00882fb0706104420a800d015a02bc28285208b0b0004001800505f60c24187831d0af20424180830309ca135403c807d00f5160e000800b0006003c003801300220db41b78375060a102c206840f07060e141ee8411082610842158453002e007c086822f046208d4121825304aa09640878261022a09a408e8123025204b4099813b028a053c0ac803f040a083410181e703c20bb40eb82e1039a0b640de81b5035a068c0cc85790216087408182ab03060a740b78583025e09bc11b83c307e608fc1278289051a0b1c0ae81ab02a606840a48197027e0aa40c0829b02da0a442bd824104760f441e983cf07aa147429580cd01ba035a2c1c0010016004c008830507ba10442098017003e04341218205041a15e4085821d020604d409e814702a2056c0b1816b053205fc1538195033e06a42c0823f05160a34149815d050a09040a9823d07a20f4c1e783d7029214ac09f80d704fa037411d80cd0a39160600480150006003c003801306ea102c206840f084210ac229825304aa096401f8203092a12ac1fa824f058a06ec16b81cb05be075417581df03ca0bd417c825d08da097a2bfc0010016002400a8003001e001c009801106da0dbc17f8375060a102c206840f07060e141ee8411082610842158453002e007c086822f046208d4121825304aa09640878261022a09a408e8123040a08342bc810b043a040c02681eb00a607a4020804703ca135c0ef835b05d614040ea849305be072c16b81bb036606ac0d081970552060414d816d02ca05740a98149027e15ec11d83a70776147405080cd0156037404d80d70afa08dc137812f026a04f40a3815102b6058c1458291047e090423984750a5515f6000800b002a000c0078007002600441b6836f060a0e0c1c2842b08a6007c086822f046208d40878261022a09a408e8123025204b4099813b028a053c0ac820d0af2042c10e810307860fcc11f85710512127c148824107a614aa2bdc0010016000c007836d06de0e0c1c2822f046208d40878261022a09a408e8123025204b413d827d027a04bc0a3826f02a208dc0ad83c3051608fa2bcc1070209) (ReplayFast.packedGroup 5 0x9bc0978135027a051c0a8815b05160a4c14e81830556091c27281f503d20bdc179825f08da09722c6c0010006001c00982fb06120c3c18e840b081a103c210842b08a6094c12a8259007e080c0f381e105da075c17081cd05b206f416382c5035606ec0d082d7032e072c15482df048e075427282eb03ea077c0f481e48b0300040058003001e001c009800500220db41b782fb06ea0c14205840d081e0e0c1c283dd0822104c20a84210856114c00b810d001a08bc11882350486094c12a8259021e098408a8269023a048c094812d026604ec0a2814f02b200fc102820303ce078417681d705c2073416c81bd0af2042c10e81030b0208fc144858d02ca0a2c0ae815b02a605440a48147027e04f42bd8135047604bc1d383bb0a3a09bc05080bf019a08dc05580c701ba0fcc04d80ad015e035c1278505058e06ac0d081970b1614842bf843104821614148824705360aa40c0458b8002002c002801107ba090c2bc810b090e162c2be829b03020aa4123834f0b091636000800b000e004c0028011060a102c206840f07ba108421584530486094c12a8259007e080c0f381e105da075c17081cd05b206f40da81ad034606642bc810b02da0a6c0c0858d0b1e0f4c2c5824105260a740c182ab048e0d3c2c2458f8002002c18283dd048615e4085858f0b0e0a741e8829304811636000800b0006003c003801300220db41b78375060a102c206840f07060e141ee84210856114c086822f046208d4121825304aa09640878261022a09a408e8123007e080c0f381e105da075c17081cd05b206f40da81ad034606640c78185053e15e410e8103079e0e9c120823b052a0a4c146829d02ba060c0a9818d0292065c09f81a104fa06ac09782c704de093c1f982368b0f00040058003001e001c009800500220db41b78375060a102c206840f07060e141ee8411082610842158453002e007c086822f046208d4121825304aa09640878261022a09a408e8123007e0814106820303ce078417681d705c2073416c81bd0af20874081858f053a05bc149828d048205742bf81530a3a052411d813f04fa04bc137823707e60f54127852b058e030c0d580c70342161c0cb843105521614123458f802a000c007800700260014008830b06ea102c206840f084210ac229801f04a6095412c803f041a080c0f381e105da075c17081cd05b206f40da81ad034606640c78183054a06341558245032e091c0d08585035610c419b81b3058e161c0dd82cf049e031c16b825108f211ec06281cb07fe154416f844505ce095a2bfc001000a004417d8305003e0094106857902120c0418180bf019a)) (q (ReplayFast.packedGroup 4 0x4c008836d06de0c141c1838507ba10442098017003e04341178231046a090c0878261022a09a408e8123040a08342bc810b043a040c2c68181053605b40b2815d02a6052409f857b04760e9c1dd851d019a037406b858b047e11cc23a83c30a5608dc120826f052204bc0b1813502b604f40a881468b170004005801106da0dbc1828383070a007c086822f046208d40878261022a09a408e8123025204b4099813b028a053c0ac820d0af2042c10e81030512162c145824102b60f4c295815107aa051c11b813d04de04d4097458d8002002400a8003001e001c00982fb06120c3c1ba831d0816103420784210856114c129825504b200fc101818b032a067c0d481b10b1a06e412782d5092e12b40e482dd03a60ba40ee81e30afe07d427282470552065c0d081ab036606ec16b81cb05be075417581df03ca0bd417c825d08da097a2bfc009002a07a417b82f304be11b412e458b8002002c00480150006003c003801306da0dbc17d8309061e0dd418e840b081a103c1c1838507ba10842158453045e08c411a824304a6095412c810f04c20454134811d024600fc10181e703c20bb40eb82e1039a0b640de81b5035a068c0cc8291053606040c58195033e06a40d881b905aa072416e81d305d207740f1858d049e125c25683f3046e) (ReplayFast.packedGroup 0 0xa00442bc83890b060c7c2c045798002002c00a8003001e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x1000000000081201004000000081000000040401810260020260 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000081201004000000081000000040401810260020260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83710015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x800000020 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800000020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x4417d8309063a109400b810d006e08142bc810b043a040c1d2831f0b3e0604150817702de0a340ae8153029204fc13e823b07620eec28f851d044e10e42d281e503be0bac0ea82e505be072c16b81bb059a0b142c482510352091c0cf82ad0b460cac2d384e5009e01640fa805300ce0bdc022805d04be133c1ae832109e9169e0028011021a15e410e8103074a10c419b8257098615a22d2c0010006001c009800500220bec184831d084a00fc0f482f903da07d40fe825f06b60d541ae84f50b4a091c27284e10712168426b45a5802e08141538589055e0b3c12885a3064209141ff85388b47150c12445a18002002c001800f000e004c1b68375081a0c3426884df00be019c02b459f8002000c0038013000a004417d8309063a10940868037007e15e410e8103074a062c1548195055e091c0cf81a9058a06ec16782d704a2072c16f81d505ce0bac0ef81e503d20be40f681f503fa097c27284e106b60d541ae843107120cdc26b8257098615a42b38451044e092418684f48b3b0004001800505f60c2418e825d0b3a05bc0bb818103160aa40ca8247033e0d3c0d484e5058a07d40dd81e905ae07940e581df05be0bac0ea459d802a00140088017003e043401b8239040a08342bc810b043a040c1d2828d0b22057418f8153029204fc09b827d04ee08ec13783b1077608dc1cd850b013e034c07a80ab01ba040404280910136033407f85710a3a147c24f8439044e167416b81cb05be075417382eb03be07940f481eb03ea07f42cf8431069e0d4412382570b1215a416784cd04a1167e0008003000e004c00282fb06120c74212801f021a08342bc8109043a0c04181810309ca13541238399054e16240ca82af059e067c12882bd094614642a483e70492093419d832509e916760008003000e004c00282fb06120c74212801f041a06ec16682c50b1209440d482bb048e128c0cf834f0a32152415684e507ce0924027824d0656014c19d8325008a13d22cdc001002a001400882fb002e007c0868239007e081410682030af20424085821d06020c0c08183a505ea0bcc0ef81e905d607ac0ea82e509aa0b7c21881cb05ae06ec16682c50b1209440d48247033e0cdc0ca8257031606040bb816f051a05740a98149027e04dc13e8277047609bc1d883bb046e0e6c285809f01a603d405580dd0202026c06680ff0a3a10e42b484cd098615c22ccc0010016002400a8003001e001c009836d06de102c206840f045e08e4087803f092e12b4242847f07e20fbc1f9825904aa08d4118823704c20454134811d024609bc13b8137027e05240a9815d051a05bc0bb8181031606540cf81a9036206e42cb81df0af60bac0de81d5036a0b7c0d681cb034606640c781850b0a108c12982d705aa06ec0e481b305ba06ac0e981a105d2065c0ee82a903c6091c2c182f303d20be40f6825f06b60d5426b45838002001417d857902120c04181858f04ba0bdc1a781eb09a916161218585053e05040b8814b0b06057c0aa4597807e080c0f282f505f2163a2cac009002a001c009840d081e00fc10181e703c212c4257825904aa0bb40eb82e08b27002c0078011002e007c086800d040a08342bc821d02060e94281807f019202ac06e809f01aa142c1cd85168b23003c0088017003e0434102820d0af2087408183a5047e0a342c380a1019a02ac06e808301a6145c1cd850a8b03002400a8005069e0974259825f06b6160426b458f8012005424b84ad04ba11b412f458d8006003c0088375002e043411c82050af2042c10e8103074a0fd41e1824f046e0b1413781a904ee067c09b8195027e062c0a4818102a605dc0b7816702be0a1c0aa823d0296050413f823b07620edc28e458b8002002400a8003001e00441848017003e043401980370472081410685790216087408183a508f211ec24b83f307ea097411b823f04de0a3c13b815f026e055409f814b029205040a9827f02ba0a1c11d828d047a0ec41db83bb02de14740bb80cd03020a8c06e818b01a6036406d8195055e142c0cf83e1086e06a412481b103720b3416a82510392154416e822307fe074c172824505d2095c19081dd0aca0bcc11381e903e613722c4c003001e0dd411c82a7055206540c0819f02ee06a40b782c5049e0fcc1fa8237047e09bc146827702ba04dc0a98149027d161e0088017021a08142bc810b043a040c1d2815d050a054c11e8149077a04fc13e823b07620edc28e45858002002c008836f002e007c086800d040a08342bc821d02060e9411a850304d201fc08e80ab0246027c050857d0a15160e001800f06ea059c147816f047e0a741fa8183049e06341638197035606822bdc1c30af6072a2c0c0010016002400a8003001e001c009836d05f60c241ba831d081a005c00f802d005e00fc102820d0406079417a81e905f209740fa81f70966138412f821b06ae0d8c269804b00d6014c038804300d2137c267821f0642139a2bdc0070026102c206840f03b6075c2bd81cd05b2094c217845704aa096416f82eb03a915fe001800f04720594145815d047e054c1e18149046e04fc137813704ed15f60088017021a08e410285790216087408183a507360e7411b826f04ee09fc11d83b1077614722bdc0070026103420781d105c2075412a82eb08b209622bcc1070209) (ReplayFast.packedGroup 6 0xdb41b782fb06120c74205840d081e109400b8019003e043401b822f0472043c01f8205041a15e4085821d02060e942bf8497095a121423f83f107de0fcc1fa84770b2e096412a8235046208dc11f81df04c215ec1758115037a075413481b505be04740d681cb0246068c137819904ee063c09b8185027e16140a4842302a6094c0ae82d7051a06ec0b781b302ee06ac0c081a10316065c0ca818d0552067c0c18247035205e40d8817103720a3c16a815f0392055416e814b03a60504174827f03ba08ec0f183b1077610c41c4834f066e162c2c1831f05e616640f482f9072e081c0fa81fd04be142c270835d01a6168406e84f5019a089c28f457f8002002c00480150006003c0038013000a00441b682fb05fa0c241ba831d081610342078017003e0434019822f0472043c01f8205041a080c0f381e10af20424085821d02060e94127857f06f60df41d4838107820f6c1b98237047e090c1188261022a045c08d812104da09d42c9823b04fa04fc0a4815302ba0a340b7829d030606342ca81970926127424c84870342096412a81ab05da0b1c0eb81bd05c2070c2bd81cd0396077c17881c505b20b7c0f282f5037e0b4412982e703d20be41648251083e122c24781ed03ea07e40d681a3057206640c782ab030a091c14f84e502e20e2419b828f04ae0a1c26185a70a1602f406980c701ba02c405d80cb0a4a15cc288845f0912088c12d824b069613ba2d3c019021a15e4085821d02060e741e48437040e169c2c080a9063e02ac11e808b077a149a2c9c011002e007c0868205041a15e4085821d02060e941d883bb0a1e032c07380dd01e6034c070850b073a14722bfc00100160054001800f00260014008836f05f60c2418e8017003e008c0868033006e08bc11c810f0222044c102820d0af20424085821d02060e9411a8267023604842bf8377070e0dfc1df83d90a1208dc11f8243013e02f406980df04da02ac06380dd01e609d40408095015e02d405c80cb019a03b409a813d028e05440ad828b02da0a6c0c0818b032a067c0d482c50b2616540c182a3053a05bc146815d0b0e054c1088149027e09f411d83b10776147c1138589037a0b3c163825103560af40d081970552091c2be83e5078a153c2908481086210d4272856100b212ec22480670aa60914030822308021374191824c8afb005c00e801f040a08342878513041610042864589801200540038013000a10342078425007e080c0f381e1038615ec0e581df03ca0bd40f482f904ba07fc236825f096212bc12c82550ab60bb416f844b05ce095c19c835109ed16560008009002a000c00282fb06120c7401f8203031a065c0d081ab058e06f42bd81df03ca0bd40f482f904ba07d4236825f0b2a07340e281bf059206b40d181990556091c1a784e48b27002400a800700260044212810d0af2042c10e8103074a127424c84870ab6122c20f85208aff00040058009002a000c0038013000a00441b682fb06120c74205840d081e005c00f810d045e08e4087803f040a08341018579043a040c1d2823104c20454134811d024604a413a8135027a051c0a8815b0afe05b40ba817f0312064c0ce81a7058606e42c982f503be15ec0de81b5058e06b40d581a3034206640cb818f030a161420c841b083a108c216845504a6095412c82d505d607240ea82dd05be074c17281cb05d20b5c0ee82ef03760b3417982c50b1209440f482f90352091c0f881f5033e13940ca843107120cdc0c5825703020a840bb816f0526059c0af8155029605042be850b013e034c05580dd01220334067859b095616322cdc59b047d1636001800f0022005c010810d006e08e410285790216087408183a5078608dc137827704fe08ec1d883bb0a3e14742c682270872083c2d2457d8012005400780050022043401e8579021208741818103074a0e6c21b857d0142033405580dd0106036c28b8569095608b425e84b904be096c120834506ae136a2c9c0010012005400180070026001417d8309063a102c206840f007e080c0f381e10b261254255848308fa097412c825508da0bb412f81d705f20b840f281cd03be07142bd82eb037e06f40ea82c9058e0b7c0d681ab0396068c0d08199032e063c0c285850846094c16a82d7039206ec16e858903a6091c174834f03ba13940f181f505ed164e0058009002a003c00380130022102c206840f002e007c086803f040a083410181e703c215e410e8103074a08fc2c9841908361074211842d08aa094c12a825905aa0bb40e481d705ba0b840e981cd05d20b640ee81bd03c60b1c0d581a1032e06340c1817902e20a3c0af8155029605042ce84b30b3e145c04180ab013e02842be850a8b3f00040018007000a004417d8309063a005c00f810d006a00dc01f8205041a080c0f38579043a040c1d2839b0a16027c06980f50156037408080850122024c06680cf01fe167c2c8816f02ee06040c582a9032a0abc123819f03520af416281bb059e0b5c12881cb05be075417382eb03be0bc40f281e905f207b40fa81f703fa097c27284e106b610c41c483370b4e095c21e8451098609242b382270b4616a41c7832709ce08941ac851907ce09322d4c007002610942c085a109e9168e01d836104560d7c12d824d08ca101c1f3854a8b3f000400180070026)) (q (ReplayFast.packedGroup 2 0x9a40da82df023a06b40e58123034609bc0cc8277031e04dc0c2813f0b0a0524211815304a6057416b828d037605bc0d98177035606040d0818b032e0654154819f048e06a40d881b905aa072416e81d305d207740f1857909ca07d40f482f705e6163a2bcc0010016002400a8003001e001c00980050022) (q (ReplayFast.packedGroup 1 0xdb41b782fb06120c74205840d081e08bc11c810f0afe121423f83f107de0fcc1fa859704b2095411a8231046e08fc0ef82610af60bac08a81bd03aa) (ReplayFast.packedGroup 0 0x40058009002a000c00780070026))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x11000000000041202004000000081000100040401810661010260 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11000000000041202004000000081000100040401810661010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83710015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x800000020 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800000020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xa2c0d5816d03420a6c0cb8181031a0aa40c18247053a13940b78431066e0a3412b815d0986054c0a4813f0b02160c28e823b04fa04bc13782370736142c06980df01ea037407981010196034407680ff0ace089c2c445838002002c00480150006003c0038013000a0dd4205840d081e0f74210842b08a6090c129825504b200fc10181e703c20bb40eb82e1039a0b640de85790212042c1818587027a051c0a8815b0b0a11b42bd81bb05ae072c16f81d505d6077c17881e505ea07a412e81f1092e1254127823f058e0a2c0d581a1032e06340c1829d05260f4422f83b90482096c1ab836709b51626005800700260044205840d081e10942088413084210ac2298017021a094c12a8259007e081410181e703c20bb40eb82e1039a0b642bc821d02060e942bd82cf04a2160428e858908ca0ffc2af45898002002c00480150006003c0038013000a0bec1848375063a102c206840f07ba10842158453002e007c121825304aa096401f8205041a080c0f381e105da075c17081cd05b206f42c3813d028e05440ad858508da15ec0dd82cf05ae09440e582df03aa0b9c17581df03ca0bd40f4825d03ea125c24a824f047e0b1c14581ab02da068414d819703020aa412384e5066e095c261855507ee14522c0c0010016002400a800f000e004c008840b081a103c1c18385084210ac2298017003e0434129825504b200fc102820d040615e410e8103074a1614236857b03760b5c0e582df03aa0bac0ef82f504ba125c24a80a1019a02ac06e808301a6145c1cd850a8af700040058009002a000c007800700260014008836d06de0bec1848375063a102c206840f07060e141ee8411082610842158453002e007c086803d045e08c411a824304a6095412c810f04c20454134811d024600fc102820d040615e4084810b043a0c0c08183a50af605ac14c817f0312064c0ce81a70b0e04f40a3815102b6161423681b30b0206ac11b81a104de065c097818d03060a740b78589049e0b141618583035206e40f4819f05aa07c40fa81950392062c15382dd0302091c0e9829b09ca0ba40b6829108620cdc0b2828b02ba08fc0a984950292097409f82f504fa077c177823b05d60eec28e81d505ca033416f825701ba072c06980db05ae142c166843704a215a425c822d097a090412d8357068a136a2c4c0010016002400a8003001e001c00980110816103420783dd0822104c210842b08a6005c00c801f021a090c129825504b200fc102820d040615e4085821d02060e942c3813d028e05440ad858506b611b423c847b092e0fd412e823f05ea0a2c14681df02da0574175829b02a607540c082a302920b7c0c5813f03960654157827d05ae067c11d81a9057a0eec28e81b1019a06e416680dd05aa094406980d90392142c2a882dd07c2081c20083ff03a60924126824505d20c841ac81dd09ce0bcc0fb81e88b0b00040058003001e001c009800505f60c241ba831d0816103420783dd084210ac229824304a6095412c8587027a051c0a8815b0b0a091c2c481f509ca0d3c2bf81df05d6075416f81cb05ae06ec2c5823f051605b414d8181031606540cf81a903620b140dc824f05aa15f40e481dd05ba0ba40e9458b80120054001800f06ea00fc2c3813d028e05440ad84ab07ea097c12782f90b051626000800b00120054001800f000e004c1ba840b081a103c1ee84210856114c121825304aa09642bd816b053205fc0c48193033a069c2c3813d028e05440ad81e903ca077c17581d505be072c16b81bb0b1206a40cf81950316060414d816d051608fc25583f504be093c17b82c303c606e40ee82d505d207240e982dc8b13002400a8003001e001c00983750816103420784210856114c129825504b206c416281b9049e0b5425681c904be0b7417b81d303c6077417445878002002c009801106da0dbc1c183850822104c00b801f021a08bc1188235021e098408a8269023a048c094812d040a08342bc810b043a040c1d2813504f604bc11d826f0776147411b80cd07360374069850a8b0b000400583dd048615ec0b5829902fe0a9c2c281950352067a2c2c0010016002400a8003001e001c00983750816103420783dd084210ac229824304a6095412c803f0406079c0f082ed03ae0b840e682d9037a161412782c5058e06ec0d582d70342072c0cb82df055207540c082eb0536077c0b681e505160be411f84ab04bd1616000800b00120054001800f000e004c205840d081e0f74210842b08a6090c129825504b200fc25683f504be08fc17c828b03ca05b40ef829b05d606040ea82a905be065c0e581a105ae06ac0dd81b28b0700040058009002a001c009840b081a103c1ee84210856114c121825304aa09642bd816b053205fc0c48193033a069c16282c3035206e40cf82d5032a07240c582dd0302074c14d82e902da077414582f3047e125412e45818002002c001800f06ea0f7412183c307e608fc127828b058a05b40d4829b033e06040ca818a8aff002400a803f0406079417a82f904ba12cc12f457d8012005401f8497095a097412f82f905e515ee000800b0006003c1b6836f07060e141178231046a043c130811504d204740918129025a04cc09d8145029e05640b1828902b608fc0a883c3028e08dc09e826f026a04ba2bcc1070209) (q (ReplayFast.packedGroup 2 0x10842158453002e007c0868037045e08c411a824304a6095412c810f04c20454134811d024600fc102820d0406079c0f082ed03ae0b840e682d9037a15e410e8103074a161c09e814702a2056c2c2846d0af606ec16782d704a2072c16f81d505ce0bac0ef81e505ea07a412e81f5092e1254127823f058e) (ReplayFast.packedGroup 1 0x40058009002a000c007800700260014008836d06de0bec1848375063a102c206840f07060e141ee84110826)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x11000000000081202004000000081000100040401810261010260 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11000000000081202004000000081000100040401810261010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83710015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x800000020 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800000020 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x27c06980ab01ba01fc06680cf0b2a15fc129823b05ae06ec0d9858d035605bc0d08197031a060c2c545998002002c003801306e2102c155818302f205c4147815f02aa052c0a0859905ae094c2108595047201fc13b80ab04fe02842bf823a8b3306ec0d981ab0342065c154858f030205bc14d85910485165e0048015007e080c0f282f505f20974236825e8b2b002c0038013001a160c21184210a05161e00080090006003c0038013000a0bec1848375063a10342078017040a0c4c18a84cf0092017402980670082011c02c858709c60d3c28045938002002c008836d06de0dc400b801f021a08bc0878205041a15e410e8103074a15f409685830462098408a813504f604bc13a823b047215fc1c280cd046a037413480d3023a142c091839b04de08da2c8c0010016000c007801300220db41b7837106ea005c00f810d045e043c102820d0af2087408183a50afa160c1188261022a106420d83db07ba08d411c826904ea047409a8123027a051c0a8815b0b1a08ec2bf80cd01f6037408080d301ee142c1cd823704de09dc09b813f0292054c0ae8165051a05b411f817507ea05fc1278189058a064c0d4819d033e069c0ca82c303160a9c16682a1048e0944189824507fe14e22c7c0150006003c1ba801f041a05dc0c082a303160aa40ca8247033e0c4c0d4858b048a06c416280cf059a093c06e825108f211ec06c83ff0aa11636000800b0006003c1b6836f06e20dd4117810f0b0608c4130811502ce057c0aa814b028209fc2c6823f07820fd41e18235049e08dc13482c5023a06a4091819f04de06540978277031609f411c8181027e0f740a4824302a60a6c0ae816d02c91636000800b0006003c1b6836f06e20dd4117810f0afa160c1188261022a0a2c146816d02ba054c0a4813f04fa04bc13a823907ba0e141218235053609a40c0811d0316048c0ca826f033e08dc0d483f3058a093a2c5c00b0026005c1028177053a060415182430316091420c841b032a14e40cf83ff0352094416681b08b13000400580090006003c003801300220db41b7837106ea1034207801700320434006822f021e08142bc810b043a040c2be85830462098408a842f0846108420f8255048608e41708275039a04d40e2813d037e051c0a8815b0b0a0e6c1f08437040e08dc2c482350a0609a403f811d0156048c050826f0afe09dc11d827f0282052c0aa815f02ce05bc14e8183031a162c0d681a303320ac41558249048e0cac18984cf0092017402980670082011c02c85870a01162e00480150006003c1ba803f040606d416481bd049e070c24b81cb04ba0b7c17a81d503be0baa2c4c00b0006003c0088375007e080c2bc810b06f60df41d483c107e208fc127828b059205b40d6829b034606040cc818b032a067c0d482c5037607040e482dd0b12092415782b1034206340d58183058e0a740de816f03860a340e5815d05be054c0ea814905d604fc0ef827d05ea08ec12e83bb0afe121c2478525017e031c05845898022005c00f810d040a08342bc821d02060e94195858903be0bac0ea82e505be072c0e181bd059e0b1c12881ab0342065c0c682a90546091c199831304ae0914227844d07fe159428880db01ba032a2c4c009002a004401f82030af2042c0f282f503d20be412e81ed03ea12cc243848f04be161c12382ab03060a740b7828d02ba054c0a4813f04fa08ec1dd857f0a4a02fc06380b08b0f0004001800500220bec184831d002e007c102820d06260c5426784e300d20e2403884d700d60d5c26945858016000c0078007002600441ba8425002e007c086800d040a08342bc821d02060e942c1850b013e034c07a80ab01ba040403f808d0122032c06680ff0a0615fc1bd837d07820fc411d8511047e093c13e82c9027e06b40a481a302a606640ae818f051a05bc14e8183054a063415581970562091c0d081ab057e0b1c0de82d1038609440e583ff08020b7c122824d05ce0c8c189832f0a6a092412b844f08a2151425b85688b0700040058003001e001c009801106e20dd4206840f002e007c086803f040a083410181e703c215e4085821d02060e942be837706f20e1c1ef83bf07de0e0c1ec8509047e093c11c8243013e02f406982750156031c06e8091012a02bc066857f047609f409f814902a60574146816f053a060c0c68197034206ac16381bd0386072c2c0825905da075c2c1842f083e095416f82e103aa073417581c503be06fc16881e505ea0b2412881e905f206b40fa81a303320ac415582470b0a0974243848b0a4116160008009002a000c00282fb06120c740868579043a040c236834f04be138c18a8249094a129c2a345838012005400380130816109401f820304a6156c16c8499095e07340e881d505d6077c0f282f505f20974236825e8b03002400a80070026102c206803f0962115c22c825304aa0b640e682e103ae076c2bd81df08da079417c825e8aff004400b810d040a15e4085821d02060e941d883bb0a3915f6000800b0006003c1b6836f045e043c08881130252048c08e857d022a0984118837f06e608dc11a826d04ce048408d457d8002002c001800f06de045c134811b046a04841c0826d046d15ee0048015000e004c207803f0406079c0f081db05da077c12c82f5093a09722bcc1070209) (ReplayFast.packedGroup 6 0x7522bec0010016001c009836d06de0dc4206810d045e043c2bc821d020615f42c1823104c204542cc858f046a09a408e81230836107421683dd04aa08e413a858907360f8411b824904de0abc13b818b026e060409f8177029205bc0a9815d02ca0a340b6823f02ea168c0bf81df03120bac15681d5033e0b7c0d481cb058a0b5c0dd4589801e004400b801f021a08141068579043a040c1d285830b32163c285809f01a602ac06e8083012203342bf823b0b1609f40dd82cf027e0b5c12881490396054c16f815d03aa0bac0ef85a3047e145c146816f02ee06040c582af049210142a0458180160054001800f000e004c00883750816103c00b801f021a003401f8205041a080c0f381e10af2087408183a50b0616642c78581035a068c0cb82b1034209240d583e10366142c0dd809f015601fc048859504a60b5c0e585890a06106c20e84550a82096423d82ed049e075c163859b037a073416c458980120054001800f000e004c1ba840d081e00fc10181e703c210ac229825504b20b7c17681d503ae0bac2cd81df039a0b640de82c7049e125c25685968b03002400a8003001e001c009837508161034207803f0406079c0f081b5037a070c2c081cb04b20bb40eb859b039a071416c81bf04a60b242178589049e095424984ad05be165c0ea81df05d5163e000800b0006003c003801306e20dd4205840d081e043401f820303ce07842bc821d020615f42cc837b06fa0f041f8838507b6163c11f824f0472090c11d827504fa04fc0a4815302ba0a340b7829d030606340cb81a103560b1c0de858104b20bb40eb859b039a071416c81bf04a60b2421781ad04aa068c2c282b107c209222ccc0010016000c007800700260dc41ba840b081a103c00c803f0406079c0f0857d06561664127857b06f60df41e0838507b608fc11c824304ea163c11d827d027e05240a9815d051a05bc14e8183031a065c0d081ab058e06f42c0825905da075c2cd81cd038a0b640df8253059210bc0d68255034616140cc82070556161c123458f802e007c102820d0af2042c1dd857f0a1e038407980e68af700040058009002a003c003801300220db41b7840b081a103c00b8019003e0434117810f007e0814106820303ce07842bc821d02060e942c1823104c204542c9813d028e05440ad816302d608d4134811d024615ec11d857f0142033405580dd00fe020c06985950a16094c1cd82070a2e161c241847d0b46091c12c825503be0bb417581d703aa166c16f81cd0396071416c82d7037e06f40dd82c9058e0b140d681ab0352068c0d0819f0332065c0ca82ab054e060c0bf858f053205bc2c882428af7002c00380130022102c2068017003e04340068205041a15e410e8103074a160c2c581bb0af605bc0b3815f02aa052c0a0827f0b3a06f416782c704a206ac0d08197031a167c12982d70396169416f8255085a10ac12185030b4201fc28580ab013d1696000800b000e004c1b8840f0afa07542d2845507ba096411c82eb04ea077c13e85a3027e08fc0a4828d02ba054a2d2c0010016000c00780070026001400882fb05fa0c2418e840f002e007c086800d007e0814106820303ce07842bc8109043a040c1d285830b2604f40a3815102b6090c2d0850b013e037c07a80ab01e6040403f808301da03fc281845304b20bb417582e703be0bc40f282f503d207d40fc85a3047e145c145816d05360604151818b05520654123819f056e0ccc189831509c60af412b824508620d3c1ff825d0986159c2a9855508d61224203825b049609341a5834709dd168e0048015092a12ac2cb45a1803204342bc821d02060e6c10382370b0e09bc123812f055209f40c0813f053605240b6815302ca05722cfc0010016001c009801106e2005c00f810d040a08342bc821d02060e942108595047201fc13b80ab04de027c11b839b0a151676000800b000e004c1b8840b081a103c086803f0406079c0f08579043a040c2be858104b20bb40eb859b039a071416c81bf04a610bc211842104aa090c11c827504ee1614137839b046d15ee00380130816103c01f820303ce07840bb81810af6091c1548197034206ac16381bd0b02096417681d70b3607340e282d9037e094c1648423035a090c0d1829d03320aac0c1459b801200540038013081a074417081d504aa0bac24c84af0b2e077a2bdc00100120054001800f000e004c002801105f60dd4205840d081e005c00c801f021a0814106857902120874180830302060e941898587099e0e44103804900ba142c0298067013e034c02380550156037426a807f019e0d3c2ca857b0a02094c0eb84a90b3606340cb81a103560b1c0de858105b209640e681d105c2075412a82eb0932165c0ef459b8016001c009840d002e08140c182a3053a09141218419083610b429c825507fe0b8412881cd05b20b3a2c5c593027a051c0a8815b0b1a0b140b781a902ee067c0c0819503151666000800b00120054001800f000e004c008836d06de102c206840f002e006400f810d045e043c102820d0af2087408183a50b0608c413081150b2604f40a3815102b6125c256848508fe0fc41f983f504b2095411a8237047e09a4145811d02da048c137859703be0bac0ea82df0396070c0de81b5035a068c0cc8599048e0c4c2c382070a16)) (q (ReplayFast.packedGroup 4 0x5022c9c0010016002400a8003001e001c009801106da0dbc1b8840d002e007c086822f021e08141068579043a040c1d285830462098408a8593027a051c0a8815b0b32163c11a8269023a048c2c0818d030605e40b882d9037a15f424b84ad08fe0fcc1fa859704aa08dc11f81df04de0a2c14782eb02da057c0ea815505be052c0e5814105ae06ec0d981ab0342163411d857f019a0374069850b07c20924157818b030205dc14d816f04860a341ee815d0472054c13b8149027e04da2c6c00100160dc42c9813d028e05440ad8581031a060c2c6827f02de09dc14e823907ba090a2bec0010016000c007800700260014008836d05f60c241ba831d081a005c00f810d001a08141068579043a040c1d285830b2604f40a3815102b6058c0b585990b1e160412782c7035606842be8243053205fc0c4858904920f84285809f01a602ac06e807f0106023c04880cd0a0615fc215823b04aa162c0dd82cf05ae09440e582df03aa0b9c17581df03ca168c0f4823f0a2e07d4145840502da0a6c0c082a9048e16142a3845104ae0cbc19b84cf09c6012426f8053008516160168583043614fa2c4c009002a001c009840d0b2604f40a3815102b60abc156818b033e06040d4829b058a05b40dd828b05ae08fc0e5847d0b4609540ef82df05d6) (q (ReplayFast.packedGroup 2 0x1154229850300fe032405580dd013e0354285839b0a2d16060038013081600fc10181e703c2160412982ed03ae164c2cd81cc8b030004005800700260db41b7822f021e160c1188261022a163c11a8269023a048c2c0818d0306108c2ca859f048601fc14e80ab02de02840b3857f02be08ec0aa827f0296) (ReplayFast.packedGroup 1 0x2c0048015001e001c0098011081e005c00f810d001a08141068579043a040c1d285830b1e160412c84850906))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x11000000000401202004000000081000200040401814261010260 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11000000000401202004000000081000200040401814261010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x14740d480a1019a0b1405580dd059e020c06980d904a2145c285847908f60f842a8858507fe09122d0c00b0006003c00380130022102c2078017003e043401f8205041a080c2bc810b043a040c1d28243053e05c42c58377070e0efc1f78509047e165c05e813f018e0524057815302ba0a340b7829d030606340cb81a103560b1c0de81c305b2072c12982df08ae107c0ea825905d6077c17a825d090e122c290458b8002002c001800f06da0034117810f0b1208dc11885930a0609841fa807f022a08fc0558269051e028408e815f0b16048c0aa823b04de052c13b814104fd167e000800b00120054001800f000e004c002801106da0bec205840f002e007c086822f021e00fc102820d0406079c2bc810902160874180830302060e4c1ca8589046e16041bd837d07820f6c1b9823f048608c414f8261022a045c08d812104da09d409a813d028e05442cd828d02de0a5414e8183031a0aac0cb8247034206ac16381bd05a2070c16c82510396094c16f845703aa0b9c12c82eb03be0bc40f282f503d20be412e81eb03e212cc24584d504be0cdc12b84c30b3a037406585110a1e11941e883b904b609041b384da8b3b004400b801f021a08141068579043a040c1d280d301b6142c21b85688b37004418f8017003e0434102820d0af2042c10e8103074a05741428153047a05241de813f0a1e09f4073823b01e60ec4070851c8b3300040058009002a003c003801300220db42058017003e0434117810f040a08342bc810b043a040c1d28589046e11fc23e842d085e08fc121825305b206f416381ab0342065c0c68183053a05bc146815d02a6052409f859706f60df41b9823104c2045408b811b024209b413a827d04760ec41dd851d0a1e038407980e68b2f0004005800f00220dbc00b801f021a08bc0878111022608141068579043a040c1d28589046e08d42c9826706ee046c284812101a609b406e8275019a09f42c5823a8b2b002400a80070026102c206840f007e11b42ca8255095e1164217825f04b2094c17c82d903ca07340ef81d105d607522cac001000e004c00282fb0816103c086857902120874180830302060e4c2c081d705be0b840ea81cd038a0b640df82530592115c0d6825903460bac0cc81df0556079412381e9069e07ac26a4581801200540038013081e00fc10181e703c2076c176858103be096423681e509620be412f45938002002c0048015001e001c009801106da0dc4206840f002e0434006822f021e00fc102820303ce07842bc810b043a040c1d28589046e08c42be858304c2095412c811505da09a40eb811d05c2048c0e6826f025e04d409e814702a2056c0b1816b053205fc0c48193033a069c16181b90b1a11d425584710b1e075416f81cb038606f416381ab0342065c0c68183053a05bc0b3815f02aa052c0a085930472140c13b807f04fe02ac11d80a107620eec28e45938016001c009800500220c7c2058425067a005c00f810d040a08342bc810b043a040c1d284110842094c16a82d7039206ec16e82c505ca06a40cf8195055a062c15381810542091c14d816d02ca05741428153047a05241de813f04fa08ec28e80a1019a02ac06e808b0132034c06d85270a521424285845d08660f8421b856d04920c4c199824504ae11ac2b245918002002c003801306e2102c145828d02da057414d8153030205240c5813f032a04dc0cf8277035208e4162842103760b5c129458f8012005401f857f05d611b40ef825f05f207922c6c00b001e001c009840b001a162411f85170106035405580dd014203242c585030476108413e8253027e0b640a481bd02a60b1c0ae81ab051a06840b78197053a06340c145898002002c001800f000e004c008836d06de0dd418f840b081a103c00b801f021a0034117810f007e0814106820303ce07842bc821d02060e941cd838106fe0f0c1f9850b046a15f4118823f049e027c069825504c202ac06e811500fe022c06580cd04d2162408e823d024604a4096858b047609ec09e814702a20a14146816f0b1a090c2818583053a108412c818304a60bb40c681d7032e0b840d081cd03560b640de82c68b1b0004005800700260dc4205840f007e080c0f381e1084611541ee825304b208e4176827503ae09f4170813f039a052416c8153037a0a1c163828f035605c40d08179032e06340c1458b8022005c08682050af2042c10e8103074a0ec41dd851c8b130c7c00b801f021a081410685790212042c10e8103077a0f341da850f0766149a2c3c009002a001c009840d081e00fc10181d105c2075412a849908b2097412c82f503be0baa2c2c197055e0aa41248313048d160e0058009002a003c00380130022005c00f810d001a08141068579043a040c1d284850906114c281807f019202ac06e809f01aa142c1cd85168b03002400a80070026103c01f820303ce07840ed82ed03be096417a849d04b915fe0048015000e004c207803f04061254241825d04b20bd40ef82ea8afb002c0048015001e001c0098011002e007c086800d040a08342bc821d02060e9423f847d085a10ac281807f019202ac06e809f01aa142c1cd85168af70b842bd81cd038a06fa2bdc009002a000c007800700260dd420781b5059206f412781c3090a072c12c82df05d607522bcc1070209) (ReplayFast.packedGroup 5 0x40058003001e0db41b8822f021e162411b8243053a05bc2cb837b06fa0f041c28373047e08e4118828d04c2045408b811b024209b413a81350b3604f40a881468b2f00040058003001e0dbc1b882350afa0efc1f78383047e08e4146859702ba04fc0a981488b2b06340cb81a103560b1c0de81c30b2a072a2bec0010016002400a8003001e001c009836d081a103c117810f0b1208dc2c081d7046215f41308255022a0b8413481cd023a071409181bf04de0b2409781ad026a068c09e8199028e063c0a8818502b6160c255848307ea09642c781d505be072c2d185930485168e000800b0006003c0038013000a0db41b882fb06120dd418e840b081a005c08682050af2042410e83010606040c1c9841d08460f74129823905ae09dc0dd8137058a04fc0d48149033e054c0ca815d02ca05b40ba817f054e091c1a784d5009a015403d805300ce01f4021805d00f2133c271831309bd160e000800b000e004c1b8840b047e0a2c0b6858308460f74129823905b209dc0de8137058e04fc0d581490342054c0cb815d031a060c2d1817902e1160e000800b00120054003801306e2102c207803f0486160c2c6829f0536096425681710302097c0c582f9032a07940cf81df03520bac16281d503760b7c0e582d704a610842c582388b0f00040058009002a000c007800700260db41b7840b081a103c117810f007e080c2c482370b02075c2c381cd038a06fc16481ad034606640c781850b321084215845307ba0e0c1c2825304aa09641218231046a0b642c98261037a125c1fa8115058e097411f826903560bd408e81a103be048c0cb82eb04de06340ea812f03060b7c09a829d039604f40b781470b22056c0a845998002002c0048015001e001c009800500220db41b7837105f60c7c205840d081e109419e8017021a08bc08782050af20424085821d06020c0c08183a50726162411b82390b3209542cf82350b42108c22a83d904a6096411882d904c206f408a82c704d206ac08e81a10246065c137818d04ee060c09b8179027e05c40a4815302ba05940b6817502fe06240c9819d034e0b0c0dc82d503920b740e982e903ba168c23a8495095611c42bf825d03aa0b9417982df03d2072c0f582d709aa06ec1668431058a09440d4819f032a062c1538181048e05dc19b816f04ae059c0af828702aa08f40a583bd028209fc11d83b10a3a028406680ab01ba022c04c859d0a52149c25e845d0ad9168e00a800f00220c7c00b801f021a081410685790216087408183a50b1208fc147828d02be0a1c0b78155047a05dc0a583bd03020a8c0a0818b04fe065411d819f0762)) (q (ReplayFast.packedGroup 4 0x54c11e8149077a04fc13e823b0a3a033406e80d301b2142c2a883e107fe161412245978002002c001800f00220db41b7837106ea005c086800d045e043c10285790216087408183a50b1208dc2c3824f07e20fbc11a823104c20454134811d024609bc2ca82390a0609dc03f827f015608ec05083b1077614722cac0010016002400a8003001e001c009801106da0dbc1b88375063e102c206840f002e007c086822f021e00fc102820d040615e4085821d02060e942c482370b0e093c23c847b092e121423f83f107de0fd412c8255046a08c411f8261022a09a408e812304de108c1ee8253047209dc09b813f0292054c0ae828d02de05dc0c0818b032a067c0d481b103720b540e482dd03a60ba40ee81e30b2a097417a81df05d6075416f81cb05ae06ec16681b304a206ac0d08197031a060c151817902e20a3c0af828702aa08f40a583bd028209fc11d83b10a3a033406e80d301b2142c2a883e107fe161412245958002002400a8003001e001c009800505f60dd4206840f021a00fc2bc8109043a0c0418181030726161c12784ad090a11fc12c825508da097c17c82f703ca07ac0ef84d505d60d3c0ea824705be0aa40e5819705ae06840dd81b30355161e000800b001200541b7858708da16540c1859707b20f6c2be82348b2f) (ReplayFast.packedGroup 3 0x9002a000c0078375007e080c2c3824f092e12b42bc81df03ca0bd417c825d08da097a2bcc0010016002400a8003001e001c009801106da0dbc1ba831f081610342078017003e0434117810f040a08342bc810b043a040c1d28589046e16040eb8587049e11e423d848508fe0fc41f783f504b2095411a8231047e098408a8269023a048c137812f026a04f40a3815102b60a2c0b6859504860a6c0c0818b032a067c0d481b105d615ec0ea81ad05be068c0e58199031e061414f8171051e057c0aa814b0282165c208842104a60b5c0dd82cd036609440d581a1032e06340c182a3053a05bc146815d050a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x11000000000401202004000000081000200040401818261010260 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11000000000401202004000000081000200040401818261010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x133c024805d00d2014c0338071008e0164035806d00de134c11484eb09da087c18a84e308620d3c2b485650a0208b425f844d089212a41ab84db04a608ec28d83ad068a09ec12d813d05e2051c0a8815b02c605ac0b9817d030e06442ca824f0b2e14542c783e9042e106c29b45978002002400a8003000e004c17e8309063a10342078017003e00ac0868033040a08342bc821d02060e8c1ce850b01be03cc07885890b160864267805d00ce016c11183eb07fe13bc12885750496127424c82b304b209540d382eb0586075416682df03960b5a2c7c0010016004c1848017003e00ac086800d040a08342bc810b043a040c1d1839d0a1602f406980c701ba02cc06580cf0af6162c10c85130a720f9420c85308b2b002400a800f002e007c0868205041a15e410e810307460e7428580df01e603b407885890b1611e423d84970aea0ffc2a8458b8002002c00480150006003c003801306da0dbc1b88375081610342078413002e007c0868039007a00341178239021e081410685790212087408183a3073a142c04f80df015603cc03f80ed0afa08d42c081d70b12162c118850304c2106c20e8423085a115408a825304aa096413482e1023a073409182d9025206f413a8135027a051c0a8815b0b1a05b40ba817f031216540cf81a9036206e416a81c905ba074c17481dd03c6163c1148597035606840cb858303020a842c88177048a0d041ad839906560cb414983190b26090415782a7048e16640ef82ef05d6075416f81cb05ae06ec16682c504a2093c23c847b095a15442ab825f08ca08b417b825b04020d1427f45998002002400a800505f600fc101857902120c0418181e505ea07a417c81eb04be1354259834f04b9160e0008009002a000c00780070026001400882fb06120dd418e840d081e109400b801f021a00dc01e803f040a0834101857902120874181810307460e7421c850b01a603d406e810101a203fc2c4818b05520abc123859306260c542c184cf02ee012402e806902de0a4c029806700e20904023805900da138c218834f0ad21594280822d097e089c2af835709b60edc1a2830704b608f4177828505ea0a3412e8495047d165e00480150006003c1ba803f040606cc16381bb049e0b5c24b84ad03960b7c0ea82eb03be079417a82f904ba11b412f45918002002c001800f00260dc41ba8413047206041508177048a05bc19483110b220bac0ea82df03960b5c0dd82c5049e0fcc1fa8237047e09bc146827702ba04dc0a98149027d16460048015000e004c212803f0406079c0ef82f103ca0bd40f482f903fa13d42c8828d047e1254255825d08da097a2c8c011002e007c0868205041a15e4085821d02060e8c1ce850b01a60374066857b02ba0a140a98149027e09f411d83b1076e147c11e8469069a096a2c7c5810afe163c0d582d70342072c0cb82df0b220b9c12b4595832a0ab40c582a70b260a8412383130489163e2c781b08b231644157859306660cc4123824505520a822c9c017003e0434102820d0af2087408183a3073a10e4285809f015602442a182488aff000c007837503660b1c167824f0afe09422c8c18b054e0a84123832f0489163e001800f06ea06ec16682c504a215fc127458d8002002c001800f00260dc4209823902ca0a2c0ae823f02a60f0c0a48237027e09bc09b82768aff002400a800f002e007c086803d040a08342bc821d02060e8c1ce850b01be03cc07680f10b1211e423d8497095a15442ab8465045a15da2c4c011002e007c013810d040a08342bc810b043a040c1d183cb073a142c06f80f301d615ec10a83d30a55162e000800b0006003c003801306de0dc41ba840b081a103c2098017003e04341178239021e04440898205041a15e410e810307460e7421c850b013e02ac048857d046a099c08d81210b020f7c1bf83bf07de0f6411b823f049e090c1368275026a04f40a3815102b60a2c0b6829b0302062c2c581a103560b1c0de81c30b0a072c12c8587039a071416c81bf05a2094c1648251085e06b412a81a305be0664173858904ae15fc2c6854304920ac40c682a90546091c19782448b1b001c0098425002e007c014810d040a08342bc821d02060e8c1ce84390a16027c055808d0122085c29a85330812151a2c4c039045216222c5c0070026109400b801f021a08141068579043a040c1d1839d0872142c04f80ab011a02440cb82af031a160c1518249048a151c2a1831107f214d22c4c015000e004c008840b081e005c00f810d040a08342bc821d02060e8c1ce84390a16027c07a80ab0202026c07f81bd0b0a09642c381cd038a0b64168825304a2113c2178569099a130c2b84587801200540038013081a00fc101858103ae074417081d504aa0bac24c84af03be079417a82f904ba11b412f4585800e004c205840d0b02075c22b845904a6095416c82e10399160e0c682a90546091c18982448b03002400a80070026103c01f820303ce07840ed82ed03be09640f282f5093a12c417c825d08da097a2bfc3330662091c12282ab054515f6005800f002e007c0868205041a15e410e810307460e7428580d301ba032c2bd837b06fa143a2bdc00b000e004c2128413002e007c0868205041a15e4085821d02060e8c1ce850b013e02ac04383bd0776146a2bcc1070209) (q (ReplayFast.packedGroup 5 0x1c403b804700b201ac03a84d30b1215ec2ca858f04460ffc23082510b0e05fc0c48193033a069c0d782cb0832108c21684550a76094c12a8259044e161416a81bd0afe07240d582dd0b1a0654153824706660c542718257069e0b9428082eb05e2096c1a2836706c213fa2c6c0010012000c007800700260bf41848375063a10342078425002e00ac01982050af204242c58219099e012402e805300ce0114023805b0b2a0cac2c7822307da0fac0cf82b7057a092c12684ef064a0d4c27a835f0a01161e000800b00260db41b78371082608bc11c810f0afa08d40ba816d0b0e0f641188261022a09a408e81230252163413a815b026a05440a3813c8b0f00040058003001e004c1b783710826005c00f810d001a08bc11c810f0222044c102820d0af2087408183a3073a142c04f80ab00fe15f411a8267023604840938273026604ec0a2814f02b2090c2818299077e05ac144823e8b0b001c009840f0b0a0b6412c85870399165e000800b0006003c003801306de0dc41ba840d0826005c00f810d001a08bc11c810f0222044c102820d0af2087408183a3073a142c04f80ab00fe15f411a8267023604842c081d70b16163c1ff8251085e108c12a82430a060b841bf83bf07de073411b823f049e071413682d104ea0b1c09a81ab027a06840a3819702a20aa40ad818105160a6c0b6458f8026005c00f802b021a08141068579043a040c1d1839d0a16034c06e80cf0b1608642bd858f0a7210a429e45958002002c001800f000e004c002836d05f60c241ba831d081a005c015802d040a162c10c84cf00920174034805300ce01c4021805900de13a4276833709c6086c26f457b8002002c001800f000e004c002836d05f60c241ba831d081a10942098017003e00a4015810d005e0034102820d0af2087408183a3073a142c04f80ab00fe02342be858b0432133c024805d00d2014c03380710086016403782170836140c1bb83df0af614dc10f84e909da137c19b84e28af7002c0048015000e004c0028011084a104c00b801f021a081410685790212042c10e810307460e741d0850b013e02f406980ab018e03740438095015e02e406580cd0af6162c2c483ed0a2614541e283af07d2148428d84810862147c21a855b093a15822c4c0010016002400a8003001e001c009800500220dbc1b882fb06120dd418e840b081a103c2128413002e007c014802b021a00bc01c803d045e08e40878111022600fc102820d0406079c2bc810902160874181810307460e7421c850b013e034c07a80ab01ba0404043808d019603fc2bd857d046a099c08d8121024e09cc2c4858b0432) (ReplayFast.packedGroup 3 0x40058003001e001c009836f06e20dd4205840d0826005c00f810d001a08bc11c810f0222044c102820d0af2087408183a3073a142c04f80ab00fe15f411a8267023604842c0858b0b1216542c783ff04a215ec121850306fe0efc1f78237047e093c1368275026a04f40a3815102b60a2c0b6829b0302062c0ca819f03520b1416781c30b0a072c129842f0b2e095412382df06660b9c12b457b8002002c0048003001e001c009800505f60c241ba831d081610342078017003e00ac0868033006e00fc102820d0406079c2bc8109043a040c1d1839d0a16034c06e80cf0b160864267804900ba01a4039805300ce)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x11000000000800202004000000081000200040401814261010260 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x11000000000800202004000000081000200040401814261010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x21041d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x800000000000000000000000000000008000000000 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800000000000000000000000000000008000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x8e42c481b3035606840cb818d03060a740b78581049e0b140d4819f032a062c0c0858d053608fc0b683c1077e0f0c0b28235046208dc0ae826102a604540a48269027e047409b812304ee09ba2c0c0010016000c007836d06de08bc08783f107de160411a82310246098408e82690229162600480150006003c0038013000a0dd4206840f002e00fc10281bb059e070412881c908860b740e982e903ba078c2c485010b0a011c0ef805305d6012402882e5099e095c19c833509ee0cdc123859904be0be4179825d092e1254127823f058e16340d581810342065c1544589807e16242c582470b32097c17c82f703ca07fc0ef859105d60b922ccc009002a000c0078375095a12ac127823f058e16340d581810342065c154458980b207d403381e900ca07942c881df05d60b922cbc59705ae06ea2c9c009002a001c009840f03aa07640ee81e30b2607a417b81e504be077c25882eb04b1164e0fa81ff0b25165e000800b00120054001800f000e004c1b88375081e161c0d981ab0342065c2cb8259090a120c22a8453049e08fc1218239058a09d40d48135033e04f40ca8147031605440c0815b053605b414545978002002c00480150006003c003801306da0dbc1ba840d081e08bc087803f0b2e14042c2804703be014c175804f03aa0b7c0e582d70b12093c24b84ad07e20fbc1f983f504ba097c11a8231046e08fc17c826105e604540ee826905d204740e9812305ba09bc0e4812f05aa04d40dc813d0362051c0d48151033e056c0ca828b031605b40c085948b130004001800505f60c2418e8587025a04cc09d8145029e056416281a9033e06542c4823f051205ac2c7817f03120a9c0c98247033a13940d38337058606e416682d504a2072422182dd05ca095a2c4c0010016002400a8003001e0db41b78371045e043c01f8587025a04cc09d8145029e056424a84ab07820efc1e1825d04be08d4118823705f20984179811503ba09a4174811d03a6048c16e857d04de07240b582d503720b0c0d3819d032606240bf8175053205b4121816507ba057411c815304ee052409f81368b2f00040058009002a000c007836d06de0dc41ba822f021e161c0968133027605140a781590b2e08fc25583c1077e0fd41e1825f046a08c4127823704c20b1408a81a904d2067c08e8195024615f4137816b02e605f40c381910336069416081b705a6071c16d85890b16091c153817f02ea0a640b6824302ca0f740ae823902a609dc0a4813f026d162602c81f500ce0bdc03281e303ba0ba40e982e305ba16440e4844305aa0b2c12845978006003c1ba8587025a04cc09d8145029e0564144816b0b1e05fc0c48193033a069c2cb824f058a06a40cf8195054e091c2c581f503d207940ef82eb03aa162416f81cb05ad165e000800b00120054001800f06da0dbc117810f095a0fc41f783f304be08d4118823704c20454134811d024609bc0978135027a051c0a8815b051605b42ca818103160aa40ca8247033e162c0d481f503620bdc0dc81e305aa07740e482e903a60b722cac00100160dc40bb829b02de090c2c083dd0471162616282c3035206e4166819f05aa09440ca82ad03920ff422182a704920b74123832b05ca162c2c4805900ce01922c9c009002a000c007800700260dd4205840f007e161c0968133027605140a7815903aa07640ee859304b2127425884850906115c12f824f047e094c17c828903ca0bcc0b581df04ba163c0ed858b02fe075c1738247054e0b842c88195039a110c0cf82d904a206a416782c48b27002400a8003001e001c0098375081600fc10181e703c2161c0968133027605140a7815905da0bac0eb82e703be0b840f28585039a0be40e2825f095a12ac127823f051205ac2c582470b1e05fc1538195033e06a416285910886094416882cf058e0b640d58253034216340cb82a90301164612b83390b11163e000800b06e2161c0ba829902da090c14583dd02b608e40a88275028e04f409a458d8002002c003801306e2161c2118421048608e414d827502da04d4145813d02b605440a3458b8002000c00282fb06120c741a784e48b13001400b801f040a083412b835109ee13ec19a8365099e134c034807100d515fe000800b00120054001800f000e004c002837105f60c241ba831d0816103c01f8587095e11fc23e8459085a10ac217825f049e08fc12c82430472094c17c827503ca04d40ef813d05d6051c0ea815103a2056c0e6828b05b205b40de829b058e06040d5818b034206540cb819f055206a412382c503760b3c2bf82d704a207d40e5844309ca073c19b82e504ad161e000800b0006003c1b6836f045e043c08881130252048c08e8587022a0984118837f06e608dc11a826d04ce048408d45878002002c001800f06de045c134811b046a04841c0826d046d16160048015007e080c0f282f505f20974259825e8b070b5c16c81cb059e0b7c12882e70886095c19a84f88b03000c00783f307ea08dc11f826f051a09dc0ae813702a6052409f457f8012005400380130816103c2578459085e097c12c825305ee0b5c0f181cb03ba073c17481d28afb000c00781630512056c11f81510786051c11b813d04de04d4097457b800a004400b801f021a08141068579043a040c1d2839f071a141a2bcc1070209) (ReplayFast.packedGroup 6 0xbd413081df022a0bac13481d5023a0b7c09181cb0afa09bc16b816b03760b140d4819f032a160c0bf8189054e064c123819d034e0b0c0dc82cd05aa09440e4844305ba074c17282e904ae07742c982f303ea07a22c1c00100160dc40ba829902da090c0b283dd02ba08e40a98277029204fc09b45798002002c00480150006003c0038013000a00441b882fb06120c74086803f040615e4085821d0206161c0968133027605140a781590afe11b4144816b0b1e05fc0c48193033a069c16181b905aa072416e8583058a06a415d819f056a0654156818b054e0604150824702ee05bc146815d02a6052409f81370b1608dc1cd83c30af608e413a813504fa04f411d814707620eec0a8815b050a0a2c0b6829b048610b422a858904a20b3416b81cb05be075417581df03ca0bd40f4825d03ea121c27284310b09162600480150022005c0868037007e081410181e70af2042c10e8103074a15fc25483fd07f6110c12482450642162411383350692147c12b80a101c20b9405580f305d6026c07782f10ae2096c24884c508ca15ba2c4c0050afe0d6c2c481e903ca077c17582e504ae164c19b805909ee019c032458983e607f42c4457b8002002c0048015000e004c0028011002e007c0868205041a15e4085821d02060e942c3812d0afe12a420884130856114c1ee8243053605b4145815b02a2051c09e827b04760eec28e80a1019a02ac06e809b01a615c42838487086616141fe84430af5161601f820303ce094416682d703960b7c0ea82eb03be0bc40f281e903e607d40fe85930b0a110421f8249048a0c842cc458b8002002c1b6836f06e208bc087858b04720f741c18385048608c411a829b04c205b408a828b04d2056c08e81510246051c137813d026a04ba2c5c00100160db41b7822f021e161c13a8277026a09bc09e8123028e04740a8815b051605b414d824307b20f6c118823504c209a408a45998002002c00480150006004c0088371063a005c08682050af2042c10e8103074a161c0968133027605140a7857f08da166413a82390822104c20b83dd04860a6c0b6828b02b60a0c0a88147027a09ec11d83bb0b1214741a480bf04b6031c2638491016202d405d85250ae60f942a64599801200540018011063a005c0868037040a15e4085821d02060e942bf846d026a09f409e823b028e0ec41dd8151050a162411383490a3e096c05f80e1098e124406380f3016a02ec07785730ade118c2a645858002002c008836d06de0dc400b810d006e08bc08782050af2042c10e8103074a161c12b82e705be072c16b82cd04a20ff41fd8249048a0c842bd813d028e05440ad8285051605b414d824307b20f6c1ee8231046a08e4130827504ee045413e8269047604741d883bb024609bc11b8589044e0d2428f825b01c2119424884c501e603bc2b745898002001c00980110612109400b8021021a00cc1028579043a040c1d2857f06b61374111858901ce03cc070851d041e0edc27a835d0479162600b801f040a08342bc810b0a2614541f283e704960c6c126457b8002002c0048015001e001c009801106e2109400b801f021a081410685790212042c10e8103074a161c096857f09520d6c236813504f609d411d823907620eec209841507060e1428e80a1017e038405580c701e6020c04480970176039c28b85630736148c1e3850f0a2a116c20184b50ae5160e0048007002610940868579043a040c2bf835b03760b3c16b825103960ff41fd844305be075417382eb04ae077c0f281e903ea07dc0fe81ff0b26091c15382a9055e0a84124824506420cd42c1836b06d213d41c784e68b270004001800505f60c2418e833709c91636000800b00120054001800700260014008837105f60c2418e803f0406079c2bc810b0b0e15fc23684230842107c121823904ea04d409e814702a216340c0818b032a067c0d482c5037607040e482dd03a60ba40ee859304ba1254243848b091e08fc2cb82eb03be0bc40f281e903de07d40fe82010af606341558197048e068427281ab066e0b1c0de82d1038609440e5844305be0b9c12b457b800e004400b8021021a00dc10285790212042c10e8103074a15fc0c182a3053a05bc146815d050a054c0a4813f04fa08ec1dd857b0a3a147c2c4820f076e089c2338427067e08f412d824506860d5418b84d9075613f22bdc00b001e0044086800d0af2042c10e8103074a028405f80cd0156031c06e807f015e02c4069857b0a420ddc281837b075214922c4c0070026004421280170042043401b82050af2087408183a50afe0d6c28e851f041e089c23384f506c2096a2cbc0010006001417d8309063a15fc1ad81d505ca0b7c0e581c3037a0b3c163825103560fec22181a104ae065c0c682a90546091c1228337066a139427b805900ce01922c9c0010006001417d8309063a00fc10182f505e6077c0f482eb03ea075417282df0396070c0de82cf058e09440d584430342095c0cb82a9048e0cdc272458d8002002c001800f06da0dbc117810f0b1a0a6c11f816d07820efc1e18165046a08c411b815d04c2054c08a814904d204fc08e8137024609dc137457f8002002c001800f000e004c1b6836f06e20dd4205840d081e08bc087857f04aa164c16f81cb038606f42cb825308ae108c21082590486)) (q (ReplayFast.packedGroup 4 0x56c16c819d051606f40d3816d058e0b0c14d81ab037206040d082d50316065c0e4819505520b740cf824703520b140dd82cf0b2e0b5c12881d90396110c0ee82df05e60b9c0f4825703ea164a2c6c0010016002400a8003001e001c009836d06de0dc4205822f021e00fc10181e703c215fc23682ed03ae0b840e681c5037e163424b83f107de0fcc1fa825d046a08c411b823f05ea09840ef811505d609a40ea811d05be048c0e5826f038604bc0de8135036a04f40d68147034605440cc815b051605b42ca8181031606540cf81a9036206e42be844304a20b3416782d70366094c0d58423084206841218239032e16040c6816f03060a722bec0010016001c0098371081615f40b785810472108412982d705aa06ec0e481b305ba06ac2bc81a1048e065c154457d800e004c205857d03920b742bc824705560aa40c18197053a068412181ab084606cc12982d7037515f600380130816070416a81bb04a606cc21181ab0486068414e8197031a060a2bcc1d305ca0ba412b81dd0b260bcc0fa81e88b1b00040058009002a000c007800700260db41b78375081608bc087803f0406161c0968133027605140a781590afe11b412782c9035a068c0cc858d04a60b640de82c7035606840cb8579047e12541e083bf0786097411a8231046e) (ReplayFast.packedGroup 3 0x10016002400a8003001e001c009837106ea102c206840f007e080c2c3857f08da163412a849908fe11f422c842d085610bc12e824f047e0964121823904a60bd413a81df026a0bac09e81d5028e07440a881cd02b60b6414581bd02da0b1c14d81ab030206840c58197032a0aa40cf824703520b140dd82cf05ae09440e584430af2073a2c6c0010016002400a8003001e001c009837106ea102c207803f0406161c0968133027605140a781590afe11b42c68259093a1214241845508a6115c12e824f047e090c11c825305ea0a2413a81df02d604d40ed858f027a075c0bf814705c206240a881cd0326)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x21000000000001202004000000081000100040401810261010260 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x21000000000001202004000000081000100040401810261010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x310441)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x20000000000000000000000000000000200000000000000000000 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000000000000000000000000000200000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1b0411)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x2000000000000000000000000000000020000 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b14 : plus l z d 14 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j16.mp) (eq.mp a))
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  by_cases h_72 : (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1)
  ·
    have b72 : plus l z d 72 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 7 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_72)
    by_cases h_8 : (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1)
    ·
      have b8 : plus l z d 8 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 7 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_8)
      exact peel_all [17,145] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b8,b72]) rfl
    ·
      have b8 : plus l z d 8 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 7 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
      by_cases h_104 : (∃ i,(z i).2.val=39 ∧ (z i).1≠(z 0).1)
      ·
        have b104 : plus l z d 104 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 104 = true ↔ (∃ i,(z i).2.val=39 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 39 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_104)
        by_cases h_40 : (∃ i,(z i).2.val=39 ∧ (z i).1=(z 0).1)
        ·
          have b40 : plus l z d 40 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 40 = true ↔ (∃ i,(z i).2.val=39 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 39 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_40)
          exact peel_all [81,209] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b40,b104]) rfl
        ·
          have b40 : plus l z d 40 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 40 = true ↔ (∃ i,(z i).2.val=39 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 39 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_40) (eq.mp a))
          exact peel_all [5,6,9,16,24,29,30,33,40,47,48,58,66,80,96,103,134,145,153,156,204,209] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b16,b20,b23,b24,b29,b33,b40,b48,b51,b67,b72,b76,b78,b102,b104]) rfl
      ·
        have b104 : plus l z d 104 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 104 = true ↔ (∃ i,(z i).2.val=39 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 39 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_104) (eq.mp a))
        by_cases h_40 : (∃ i,(z i).2.val=39 ∧ (z i).1=(z 0).1)
        ·
          have b40 : plus l z d 40 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 40 = true ↔ (∃ i,(z i).2.val=39 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 39 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_40)
          by_cases h_83 : (∃ i,(z i).2.val=18 ∧ (z i).1≠(z 0).1)
          ·
            have b83 : plus l z d 83 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 83 = true ↔ (∃ i,(z i).2.val=18 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 18 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_83)
            by_cases h_19 : (∃ i,(z i).2.val=18 ∧ (z i).1=(z 0).1)
            ·
              have b19 : plus l z d 19 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 19 = true ↔ (∃ i,(z i).2.val=18 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 18 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_19)
              exact peel_all [39,167] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b19,b83]) rfl
            ·
              have b19 : plus l z d 19 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 19 = true ↔ (∃ i,(z i).2.val=18 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 18 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_19) (eq.mp a))
              exact peel_all [5,6,9,16,24,29,30,33,38,40,47,48,58,66,81,96,103,134,145,153,167,204,208] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b16,b19,b20,b23,b24,b29,b33,b40,b48,b51,b67,b72,b76,b83,b102,b104]) rfl
          ·
            have b83 : plus l z d 83 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 83 = true ↔ (∃ i,(z i).2.val=18 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 18 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_83) (eq.mp a))
            by_cases h_19 : (∃ i,(z i).2.val=18 ∧ (z i).1=(z 0).1)
            ·
              have b19 : plus l z d 19 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 19 = true ↔ (∃ i,(z i).2.val=18 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 18 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_19)
              exact peel_all [5,6,9,16,24,29,30,33,39,40,47,48,58,66,81,96,103,134,145,153,156,166,204,208] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b16,b19,b20,b23,b24,b29,b33,b40,b48,b51,b67,b72,b76,b78,b83,b102,b104]) rfl
            ·
              have b19 : plus l z d 19 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 19 = true ↔ (∃ i,(z i).2.val=18 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 18 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_19) (eq.mp a))
              exact peel_all [5,6,9,16,24,29,30,33,38,40,47,48,58,66,81,96,103,134,145,153,156,166,204,208] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b16,b19,b20,b23,b24,b29,b33,b40,b48,b51,b67,b72,b76,b78,b83,b102,b104]) rfl
        ·
          have b40 : plus l z d 40 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 40 = true ↔ (∃ i,(z i).2.val=39 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 39 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_40) (eq.mp a))
          by_cases h_81 : (∃ i,(z i).2.val=16 ∧ (z i).1≠(z 0).1)
          ·
            have b81 : plus l z d 81 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 81 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 16 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_81)
            by_cases h_17 : (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1)
            ·
              have b17 : plus l z d 17 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 16 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_17)
              exact peel_all [5,35] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b17]) rfl
            ·
              have b17 : plus l z d 17 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 16 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_17) (eq.mp a))
              exact peel_all [5,6,9,16,24,29,30,33,40,47,48,58,66,80,96,103,134,145,153,156,163,204,208] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b16,b20,b23,b24,b29,b33,b40,b48,b51,b67,b72,b76,b78,b81,b102,b104]) rfl
          ·
            have b81 : plus l z d 81 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 81 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 16 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_81) (eq.mp a))
            by_cases h_17 : (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1)
            ·
              have b17 : plus l z d 17 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 16 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_17)
              exact peel_all [5,35] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b17]) rfl
            ·
              have b17 : plus l z d 17 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 16 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_17) (eq.mp a))
              exact peel_all [5,6,9,16,24,29,30,33,34,40,47,48,58,66,80,96,103,134,145,153,156,162,204,208] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b16,b17,b20,b23,b24,b29,b33,b40,b48,b51,b67,b72,b76,b78,b81,b102,b104]) rfl
  ·
    have b72 : plus l z d 72 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 7 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_72) (eq.mp a))
    by_cases h_8 : (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1)
    ·
      have b8 : plus l z d 8 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 7 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_8)
      by_cases h_81 : (∃ i,(z i).2.val=16 ∧ (z i).1≠(z 0).1)
      ·
        have b81 : plus l z d 81 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 81 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 16 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_81)
        by_cases h_17 : (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1)
        ·
          have b17 : plus l z d 17 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 16 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_17)
          exact peel_all [5,35] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b17]) rfl
        ·
          have b17 : plus l z d 17 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 16 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_17) (eq.mp a))
          exact peel_all [5,6,9,17,29,30,33,40,47,48,58,66,96,103,134,144,153,156,163,204] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b14,b15,b16,b20,b23,b24,b29,b33,b48,b51,b67,b72,b76,b78,b81,b102]) rfl
      ·
        have b81 : plus l z d 81 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 81 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 16 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_81) (eq.mp a))
        by_cases h_17 : (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1)
        ·
          have b17 : plus l z d 17 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 16 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_17)
          exact peel_all [5,35] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b17]) rfl
        ·
          have b17 : plus l z d 17 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 16 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_17) (eq.mp a))
          exact peel_all [5,6,9,17,24,29,30,33,34,40,47,48,58,66,96,103,134,144,153,156,162,204] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b16,b17,b20,b23,b24,b29,b33,b48,b51,b67,b72,b76,b78,b81,b102]) rfl
    ·
      have b8 : plus l z d 8 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 7 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
      exact peel_all [5,6,9,16,24,29,30,33,40,47,48,58,66,96,103,134,144,153,156,204] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b14,b15,b16,b20,b23,b24,b29,b33,b48,b51,b67,b72,b76,b78,b102]) rfl
