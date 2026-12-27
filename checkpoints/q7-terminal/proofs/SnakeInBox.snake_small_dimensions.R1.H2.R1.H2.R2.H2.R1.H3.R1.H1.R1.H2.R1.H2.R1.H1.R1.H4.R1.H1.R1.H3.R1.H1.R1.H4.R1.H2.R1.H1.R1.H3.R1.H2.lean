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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4211067))) (.fork (leaf 4522433) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 4243765))) (.fork (.fork (leaf 138003676356763) (leaf 466329117457)) (.fork (leaf 70926889590849) (leaf 16084282273381965851))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 136902151184565) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 442166977231)) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 4506053) (.fork (leaf 62129454243881) (leaf 52615184480))) (.fork (.fork (leaf 118209782161559) (leaf 55597677)) (.fork (leaf 42548682827) (leaf 4587997))))) :=
  ⟨⟨⟨(monoC true 18 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 97318524526761) (leaf 1129071441495734758279360872520))) (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 140200551768223)))) (.fork (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 54516201) (leaf 72018749857795))) (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 121510599237829) (leaf 51004375112))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 41206341687) (leaf 434381398715))) (.fork (.fork (leaf 4292977) (leaf 105014166282395)) (.fork (leaf 141304358904001) (leaf 59930162339885)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 689))) (.fork (.fork (leaf 123709890961569) (leaf 113811198713999)) (.fork (leaf 124806583574659) (leaf 475457037097))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 131403519221807) (.fork (leaf 4588029) (leaf 96211495673895))) (.fork (leaf 54225993848) (.fork (leaf 135804115935383) (leaf 55794309)))) (.fork (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 138005018599635))) (.fork (.fork (leaf 472101184289) (leaf 38118957065)) (.fork (leaf 99509627953189) (leaf 4473219))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538825) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 123709085524113)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 139105066770555) (leaf 124807926014083))) (.fork (.fork (leaf 130307766132963) (leaf 85222285795459)) (.fork (leaf 452503003883) (leaf 601))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 4506095) (leaf 467537224469))) (.fork (leaf 70926621089857) (.fork (leaf 67627146567755) (leaf 460020114175)))) (.fork (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 4571533))) (.fork (.fork (leaf 54139323) (leaf 1143928535577249675705230409806)) (.fork (leaf 140204444672183) (leaf 89618989211651))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 96211495673899) (leaf 455724622579))) (.fork (.fork (leaf 42817151055) (leaf 35737953542185)) (.fork (leaf 123710025097375) (leaf 53598585)))) (.fork (.fork (leaf 4506097) (.fork (leaf 106113677910161) (leaf 470893077275))) (.fork (.fork (leaf 67626072629275) (leaf 107213323526147)) (.fork (leaf 4243787) (leaf 102815008776219))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358510783) (.fork (leaf 4563499) (leaf 54696447))) (.fork (leaf 4260137) (.fork (leaf 58384681) (leaf 97318390046765)))) (.fork (.fork (leaf 4489723) (.fork (leaf 51809779796) (leaf 4588005))) (.fork (.fork (leaf 55450203) (leaf 42334217805837)) (.fork (leaf 42145980485) (leaf 435992208065))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 122606218076303) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 141304224686273) (leaf 4456857)) (.fork (leaf 56367819) (leaf 106115691307167)))) (.fork (.fork (leaf 124801751244899) (.fork (leaf 54352341) (leaf 62127843418129))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333)) (.fork (leaf 140204578889951) (leaf 96214717030447))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023808577) (.fork (leaf 15976165094388424707) (leaf 106115288719541))) (.fork (leaf 43756789853) (.fork (leaf 94018647187587) (leaf 53926305)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 123708011454609) (leaf 4571523))) (.fork (.fork (leaf 4538779) (leaf 1109271653573455062324326170688)) (.fork (leaf 48453926946) (leaf 129207851573347))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 450892194535) (leaf 4424185))) (.fork (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)) (.fork (leaf 4571585) (leaf 49796268086)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4538769) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 70926889525313))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44964896879) (.fork (leaf 96210421899303) (leaf 4587973))) (.fork (leaf 66527500754985) (.fork (leaf 55614063) (leaf 31339772813353)))) (.fork (.fork (leaf 53565813) (.fork (leaf 4424177) (leaf 88521357598865))) (.fork (.fork (leaf 57465681) (leaf 132503030849709)) (.fork (leaf 67626206978075) (leaf 123709622493337))))) :=
  ⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 5 2 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107211712913411) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 56548065) (leaf 792339658304644129070137147440)) (.fork (leaf 54663675) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 1044890912811712427400822308902) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 4243837) (leaf 1119166711812874212685653246020)) (.fork (leaf 51407077454) (leaf 4473317))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 453979579121) (.fork (leaf 42334217707533) (leaf 623))) (.fork (leaf 53205321) (.fork (leaf 851768033450251791294590943256) (leaf 141304224751841)))) (.fork (.fork (leaf 4473321) (.fork (leaf 461496689413) (leaf 106115691372719))) (.fork (.fork (leaf 42686259806) (leaf 58203051)) (.fork (leaf 457201197817) (leaf 4522423))))) :=
  ⟨⟨⟨(incC true 15 31 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 3 2 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55528894341157) (.fork (leaf 136905641205941) (leaf 106113677861009))) (.fork (.fork (leaf 57662313) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 4440475)))) (.fork (.fork (leaf 464852542219) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 137997233119323) (leaf 4243795)) (.fork (leaf 1247920940039705221736103870584) (leaf 58384725))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 4522451) (leaf 70926889607261))) (.fork (leaf 50601672770) (.fork (leaf 134706081079523) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4972718) (.fork (leaf 53008689) (leaf 57105189))) (.fork (.fork (leaf 131403384741935) (leaf 141304358969569)) (.fork (leaf 68727060930605) (leaf 15940171481205268579))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),⟨(monoC true 2 1 (by decide)),(monoC true 24 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1208302022488926717672722595944) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 443643552467)) (.fork (leaf 124805644050563) (leaf 58022805)))) (.fork (.fork (leaf 4235779) (.fork (leaf 97318524477487) (leaf 96214716899371))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 4588017) (leaf 57613155))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 132503030833297) (leaf 136904298930329))) (.fork (leaf 4432411) (.fork (leaf 120406926319643) (leaf 464449839883)))) (.fork (.fork (leaf 4325697) (.fork (leaf 129207986053219) (leaf 114908697059465))) (.fork (.fork (leaf 137997098901619) (leaf 58384693)) (.fork (leaf 70927023825015) (leaf 52212482138))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(endC h 25 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 118208171548823) (.fork (leaf 95117218521101) (leaf 631))) (.fork (.fork (leaf 110511187435657) (leaf 437334549187)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4506031) (leaf 4227417))) (.fork (.fork (leaf 141303956250817) (leaf 123709622509721)) (.fork (leaf 18143888236565) (leaf 128107132035209))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 105015642808479))) (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 4473335)))) (.fork (.fork (leaf 58399683) (.fork (leaf 85214097530891) (leaf 119307280507029))) (.fork (.fork (leaf 458543538941) (leaf 136901614297269)) (.fork (leaf 53959077) (leaf 56628540153895))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 31 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 18 37 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473577759523) (.fork (leaf 101716972740661) (leaf 56908557))) (.fork (.fork (leaf 4424129) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 4497955) (.fork (leaf 58384761) (leaf 140204713140347))) (.fork (.fork (leaf 4243835) (leaf 4555201)) (.fork (leaf 55530505150469) (leaf 4473315))))) :=
  ⟨⟨⟨(incC true 28 56 8 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506001) (.fork (leaf 57729259741193) (leaf 101716973494325))) (.fork (leaf 593) (.fork (leaf 138003407855771) (leaf 1223161534459014884902752075886)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4506055) (leaf 16079778123998781467))) (.fork (.fork (leaf 136905372803273) (leaf 458812007165)) (.fork (leaf 665) (leaf 35738356211759))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 18 37 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141302345244833) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 61026049810471) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 635)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 437603017411) (leaf 68727329169461))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)) (.fork (leaf 106114751783085) (leaf 4243763))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 80823433846787) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (leaf 56531679) (.fork (leaf 4424161) (leaf 54532587)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 72019286728707) (leaf 138004481663099))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860)) (.fork (leaf 55401045) (leaf 615))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 21 7 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35736342732817) (.fork (leaf 4309361) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 132507192074449) (leaf 141304358772929)) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))) (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 54303183)) (.fork (leaf 4407759) (leaf 58186665))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54494462076) (.fork (leaf 457066963705) (leaf 645))) (.fork (leaf 53778831) (.fork (leaf 29140078370853) (leaf 66528440279095)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 57645927) (leaf 40134925950981))) (.fork (.fork (leaf 68725718556749) (leaf 569)) (.fork (leaf 99509627953173) (leaf 4497955))))) :=
  ⟨⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 6 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 46732801122309)) (.fork (leaf 114909770817677) (leaf 54876693)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 137997233119347) (leaf 48934106603603))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 58384717)) (.fork (leaf 140204578857083) (leaf 124808194449539))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134705812644067) (.fork (leaf 98416693764227) (leaf 55253571))) (.fork (leaf 134702322458677) (.fork (leaf 52822711) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 443509318355))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 58006419) (leaf 4440573))) (.fork (.fork (leaf 4587989) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 140202833862815)))) (.fork (.fork (leaf 4530727) (.fork (leaf 123705863954577) (leaf 106114751766673))) (.fork (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259)) (.fork (leaf 136904835801289) (leaf 16480616639220310139))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 120407194820635) (leaf 45631544647683))) (.fork (leaf 46843117578) (.fork (leaf 4260161) (leaf 4588001)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 4276521) (leaf 58384685))) (.fork (.fork (leaf 130304007577645) (leaf 4522491)) (.fork (leaf 454248047345) (leaf 629))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 104] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67627683438675) (.fork (leaf 122608365592731) (leaf 141304224555201))) (.fork (.fork (leaf 138004616012003) (leaf 4473241)) (.fork (leaf 461765157637) (leaf 140200686117039)))) (.fork (.fork (leaf 124802288115811) (.fork (leaf 1188499817268446144018875940960) (leaf 58383297))) (.fork (.fork (leaf 105015105904687) (leaf 66526426882133)) (.fork (leaf 140204578889919) (leaf 15971660945005240323))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 55958169) (leaf 653))) (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 134705544077493)))) (.fork (.fork (leaf 4596271) (.fork (leaf 4571547) (leaf 56892171))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 129207851311203)) (.fork (leaf 990414901474535384244131266576) (leaf 55056939))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),⟨(monoC true 18 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 58384743))) (.fork (.fork (leaf 139105067163771) (leaf 4596271)) (.fork (leaf 4555235) (leaf 4571537)))) (.fork (.fork (leaf 452368769771) (.fork (leaf 599) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 96218475782191) (leaf 56138415)) (.fork (leaf 136901614280857) (leaf 671))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(endC h 50 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 14 28 4 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69823350956087) (.fork (leaf 4505997) (leaf 54122937))) (.fork (leaf 140204444672231) (.fork (leaf 473980461859) (leaf 4440493)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 57731273269289) (leaf 455590388467))) (.fork (.fork (leaf 5218380) (leaf 123710025162911)) (.fork (leaf 53582199) (leaf 4456945))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel)),⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106113677910169) (.fork (leaf 470758843163) (leaf 89620063739907))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435)) (.fork (leaf 87421577486363) (leaf 125909315919971)))) (.fork (.fork (leaf 4522465) (.fork (leaf 54680061) (leaf 4301323))) (.fork (.fork (leaf 4407803) (leaf 4309293)) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel)),⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (leaf 435857973953) (.fork (leaf 4391281) (leaf 122606218076311)))) (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))) (.fork (.fork (leaf 4506089) (leaf 56351433)) (.fork (leaf 106115691372703) (leaf 54335955))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 3 7 2 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 25 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506063) (.fork (leaf 476799378221) (leaf 70927023808625))) (.fork (.fork (leaf 136904835915977) (leaf 55827081)) (.fork (leaf 43488321625) (leaf 85221614641283)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 123705863905425) (leaf 472369652513))) (.fork (.fork (leaf 68725718491165) (leaf 38655893521)) (.fork (leaf 4538755) (leaf 4489627))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 48185458718) (leaf 127008828055651))) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 55024167) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 68727732084845))) (.fork (.fork (leaf 130307497681093) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 4424117))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 467805692693) (.fork (leaf 141304358969537) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376)) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399)))) (.fork (.fork (leaf 681) (.fork (leaf 96217938927759) (leaf 124805778268291))) (.fork (.fork (leaf 475322802985) (leaf 105015240155183)) (.fork (leaf 4522493) (leaf 4235779))))) :=
  ⟨⟨⟨(incC true 24 49 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 29 59 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 66524279119913))) (.fork (leaf 53746059) (.fork (leaf 138005152948451) (leaf 40133315338245)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 4473289))) (.fork (.fork (leaf 102814740209691) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 133606032564323))))) :=
  ⟨⟨⟨(monoC true 17 5 (by decide)),⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 6 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901611) (.fork (leaf 141303956185305) (leaf 4506023))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)) (.fork (leaf 4440517) (leaf 66528037642343)))) (.fork (.fork (leaf 42414448713) (.fork (leaf 4522461) (leaf 53401953))) (.fork (.fork (leaf 66528306044981) (leaf 4243789)) (.fork (leaf 1228113899115955196763739390064) (leaf 4456863))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141303956119745) (.fork (leaf 757673105447744466510940487698) (leaf 18143888236557))) (.fork (leaf 16512158879041675419) (.fork (leaf 4571545) (leaf 56498907)))) (.fork (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 54483429) (leaf 4522487)) (.fork (leaf 478410187567) (leaf 37933755179011))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 131403384971311) (.fork (leaf 70926889590897) (leaf 136904835899593))) (.fork (.fork (leaf 55990941) (leaf 35738221977645)) (.fork (leaf 442032743119) (leaf 4440565)))) (.fork (.fork (leaf 57826173) (.fork (leaf 134702322065461) (leaf 466194883345))) (.fork (.fork (leaf 4456897) (leaf 4243813)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 28 9 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (leaf 58384765) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 136904298930389) (leaf 89619526868995))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463)) (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573))))) :=
  ⟨⟨⟨(incC true 13 26 6 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 61 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1104319288916514748262167855166) (.fork (leaf 4456929) (leaf 72020360470531))) (.fork (.fork (leaf 138004481400955) (leaf 4243757)) (.fork (leaf 886434585716887172541300916262) (leaf 51272843340)))) (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 41743278143))) (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 53188935)) (.fork (leaf 4334095) (leaf 822053845287203942044074016780))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel)),(carry (missingC h 37 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 5 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 57252663) (leaf 141304224751857))) (.fork (leaf 120406925860891) (.fork (leaf 119311039013061) (leaf 16512123694669062235)))) (.fork (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 56335047) (leaf 124801751228515))) (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel)),⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 4473271) (leaf 29140078338053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 51132995575837))) (.fork (.fork (leaf 99513654517813) (leaf 4505987)) (.fork (leaf 4407707) (leaf 133606166782051))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),⟨(incC true 30 61 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),⟨(incC true 27 55 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54893079) (.fork (leaf 132506252353681) (leaf 137997233119339))) (.fork (leaf 4211027) (.fork (leaf 1247918824308831417896466317432) (leaf 4243797)))) (.fork (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 50467438656))) (.fork (.fork (leaf 128108474425541) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 134702322327605))))) :=
  ⟨⟨⟨(monoC true 12 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 467671458581) (leaf 131404458745903))) (.fork (.fork (leaf 141304358969585) (leaf 62129722662957)) (.fork (leaf 16404006515675783203) (leaf 460154348287)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 54155709))) (.fork (.fork (leaf 4571565) (leaf 4465183)) (.fork (leaf 53689057392) (leaf 455858856691))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 66524816023605))) (.fork (leaf 4555249) (.fork (leaf 123708011454623) (leaf 132504104607917)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 4407683) (leaf 4424137))) (.fork (.fork (leaf 16476112489837125755) (leaf 102814740275227)) (.fork (leaf 56695539) (leaf 4292929))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54712833) (.fork (leaf 4309289) (leaf 137997233135739))) (.fork (.fork (leaf 95118829920301) (leaf 4555259)) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 42280214599) (leaf 4440541))) (.fork (.fork (leaf 53385567) (leaf 67627683438643)) (.fork (leaf 1025081454921766890906921844766) (leaf 141303956250849))))) :=
  ⟨⟨⟨(monoC true 11 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 140200686117023))) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 478275953455) (leaf 7147429601283)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 70927023743041) (leaf 85214097530899))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 101717107974297) (leaf 441898509007))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 57809787) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 70926084202577) (leaf 466060649233)) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (.fork (leaf 4473337) (leaf 58384753)) (.fork (leaf 139105067032699) (leaf 124807791796355))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),⟨(monoC true 28 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 50064736314) (.fork (leaf 4588003) (leaf 85222151577731))) (.fork (leaf 55237185) (.fork (leaf 134702859460661) (leaf 40266702889)))) (.fork (.fork (leaf 4374837) (.fork (leaf 139103322218709) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 57072417) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 4538765))))) :=
  ⟨⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 14 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 7 (by decide)),(monoC true 19 6 (by decide))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 443375084243) (.fork (leaf 62127843434573) (leaf 57990033))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 61027123585067) (leaf 4522453)))) (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 5218508))) (.fork (.fork (leaf 140202833862863) (leaf 4489713)) (.fork (leaf 123705863954585) (leaf 67626072694811))))) :=
  ⟨⟨⟨(incC true 8 16 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4374835) (.fork (leaf 119311307448473) (leaf 107212249784323))) (.fork (leaf 1218209169838954549289179250796) (.fork (leaf 87421577420827) (leaf 127008827564131)))) (.fork (.fork (leaf 46574649350) (.fork (leaf 4538849) (leaf 4227369))) (.fork (.fork (leaf 4440571) (leaf 4555237)) (.fork (leaf 454113813233) (leaf 42334217674757))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 625) (.fork (leaf 1178586625400023222798062420060) (leaf 67627817787491))) (.fork (.fork (leaf 141304224686305) (leaf 4424089)) (.fork (leaf 461630923525) (leaf 58219437)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 457335431929) (leaf 4571575))) (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 30239724216359) (leaf 139104664461493))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 7 (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),⟨(incC true 17 35 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123708011454617) (.fork (leaf 577) (leaf 4563499))) (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)))) (.fork (.fork (leaf 133606435217507) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 138005018534011)) (.fork (leaf 125908377215173) (leaf 4440501))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4260209) (.fork (leaf 141304358904033) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 106115557138605) (leaf 46173003905)) (.fork (leaf 443777786579) (leaf 124806046703747)))) (.fork (.fork (leaf 58039191) (.fork (leaf 4268551) (leaf 61027123585063))) (.fork (.fork (leaf 643) (leaf 53762445)) (.fork (leaf 54429248413699) (leaf 138005287166179))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 11 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57629541) (.fork (leaf 99509896421429) (leaf 4465183))) (.fork (leaf 4506057) (.fork (leaf 140203907735783) (leaf 120406926254107)))) (.fork (.fork (leaf 464584073995) (.fork (leaf 29139004465157) (leaf 4571583))) (.fork (.fork (leaf 47380054034) (leaf 4374849)) (.fork (leaf 125909316690019) (leaf 54843921))))) :=
  ⟨⟨⟨(monoC true 27 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 22 44 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506252353737) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 58384705) (leaf 34637770743847)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)))) (.fork (.fork (leaf 633) (.fork (leaf 437468783299) (leaf 66528305913909))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)) (.fork (leaf 4571567) (leaf 141303419248833))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792))) (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917)))) (.fork (.fork (leaf 56515293) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (.fork (leaf 123709085573321) (leaf 931005867666333557036501762104)) (.fork (leaf 7129) (leaf 135804116066455))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 21 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [99, 123, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85218258296859) (.fork (leaf 458677773053) (leaf 106115288703129))) (.fork (.fork (leaf 33538661785629) (leaf 980510172086854270676569718796)) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 4407779))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4555257))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),⟨(incC true 18 37 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4211067))) (.fork (leaf 4522433) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 4243765))) (.fork (.fork (leaf 138003676356763) (leaf 466329117457)) (.fork (leaf 70926889590849) (leaf 16084282273381965851))))) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 136902151184565) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 442166977231)) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 4506053) (.fork (leaf 62129454243881) (leaf 52615184480))) (.fork (.fork (leaf 118209782161559) (leaf 55597677)) (.fork (leaf 42548682827) (leaf 4587997)))))) (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 97318524526761) (leaf 1129071441495734758279360872520))) (.fork (leaf 16404059292234702979) (.fork (leaf 139104396091565) (leaf 140200551768223)))) (.fork (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 54516201) (leaf 72018749857795))) (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 121510599237829) (leaf 51004375112))))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 41206341687) (leaf 434381398715))) (.fork (.fork (leaf 4292977) (leaf 105014166282395)) (.fork (leaf 141304358904001) (leaf 59930162339885)))) (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 689))) (.fork (.fork (leaf 123709890961569) (leaf 113811198713999)) (.fork (leaf 124806583574659) (leaf 475457037097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131403519221807) (.fork (leaf 4588029) (leaf 96211495673895))) (.fork (leaf 54225993848) (.fork (leaf 135804115935383) (leaf 55794309)))) (.fork (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 138005018599635))) (.fork (.fork (leaf 472101184289) (leaf 38118957065)) (.fork (leaf 99509627953189) (leaf 4473219))))) (.fork (.fork (.fork (leaf 4538825) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 4399639) (leaf 125909316427875)) (.fork (leaf 54860307) (leaf 123709085524113)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 139105066770555) (leaf 124807926014083))) (.fork (.fork (leaf 130307766132963) (leaf 85222285795459)) (.fork (leaf 452503003883) (leaf 601)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 4506095) (leaf 467537224469))) (.fork (leaf 70926621089857) (.fork (leaf 67627146567755) (leaf 460020114175)))) (.fork (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 4571533))) (.fork (.fork (leaf 54139323) (leaf 1143928535577249675705230409806)) (.fork (leaf 140204444672183) (leaf 89618989211651))))) (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 96211495673899) (leaf 455724622579))) (.fork (.fork (leaf 42817151055) (leaf 35737953542185)) (.fork (leaf 123710025097375) (leaf 53598585)))) (.fork (.fork (leaf 4506097) (.fork (leaf 106113677910161) (leaf 470893077275))) (.fork (.fork (leaf 67626072629275) (leaf 107213323526147)) (.fork (leaf 4243787) (leaf 102815008776219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358510783) (.fork (leaf 4563499) (leaf 54696447))) (.fork (leaf 4260137) (.fork (leaf 58384681) (leaf 97318390046765)))) (.fork (.fork (leaf 4489723) (.fork (leaf 51809779796) (leaf 4588005))) (.fork (.fork (leaf 55450203) (leaf 42334217805837)) (.fork (leaf 42145980485) (leaf 435992208065))))) (.fork (.fork (.fork (leaf 122606218076303) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 141304224686273) (leaf 4456857)) (.fork (leaf 56367819) (leaf 106115691307167)))) (.fork (.fork (leaf 124801751244899) (.fork (leaf 54352341) (leaf 62127843418129))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333)) (.fork (leaf 140204578889951) (leaf 96214717030447)))))) (.fork (.fork (.fork (.fork (leaf 70927023808577) (.fork (leaf 15976165094388424707) (leaf 106115288719541))) (.fork (leaf 43756789853) (.fork (leaf 94018647187587) (leaf 53926305)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 123708011454609) (leaf 4571523))) (.fork (.fork (leaf 4538779) (leaf 1109271653573455062324326170688)) (.fork (leaf 48453926946) (leaf 129207851573347))))) (.fork (.fork (.fork (leaf 990414902064831194602836918288) (.fork (leaf 450892194535) (leaf 4424185))) (.fork (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)) (.fork (leaf 4571585) (leaf 49796268086)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4538769) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 70926889525313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44964896879) (.fork (leaf 96210421899303) (leaf 4587973))) (.fork (leaf 66527500754985) (.fork (leaf 55614063) (leaf 31339772813353)))) (.fork (.fork (leaf 53565813) (.fork (leaf 4424177) (leaf 88521357598865))) (.fork (.fork (leaf 57465681) (leaf 132503030849709)) (.fork (leaf 67626206978075) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 107211712913411) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 56548065) (leaf 792339658304644129070137147440)) (.fork (leaf 54663675) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 1044890912811712427400822308902) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 4243837) (leaf 1119166711812874212685653246020)) (.fork (leaf 51407077454) (leaf 4473317)))))) (.fork (.fork (.fork (.fork (leaf 453979579121) (.fork (leaf 42334217707533) (leaf 623))) (.fork (leaf 53205321) (.fork (leaf 851768033450251791294590943256) (leaf 141304224751841)))) (.fork (.fork (leaf 4473321) (.fork (leaf 461496689413) (leaf 106115691372719))) (.fork (.fork (leaf 42686259806) (leaf 58203051)) (.fork (leaf 457201197817) (leaf 4522423))))) (.fork (.fork (.fork (leaf 55528894341157) (.fork (leaf 136905641205941) (leaf 106113677861009))) (.fork (.fork (leaf 57662313) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 4440475)))) (.fork (.fork (leaf 464852542219) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 137997233119323) (leaf 4243795)) (.fork (leaf 1247920940039705221736103870584) (leaf 58384725))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 4522451) (leaf 70926889607261))) (.fork (leaf 50601672770) (.fork (leaf 134706081079523) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 4972718) (.fork (leaf 53008689) (leaf 57105189))) (.fork (.fork (leaf 131403384741935) (leaf 141304358969569)) (.fork (leaf 68727060930605) (leaf 15940171481205268579))))) (.fork (.fork (.fork (leaf 1208302022488926717672722595944) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 443643552467)) (.fork (leaf 124805644050563) (leaf 58022805)))) (.fork (.fork (leaf 4235779) (.fork (leaf 97318524477487) (leaf 96214716899371))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 4588017) (leaf 57613155)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 132503030833297) (leaf 136904298930329))) (.fork (leaf 4432411) (.fork (leaf 120406926319643) (leaf 464449839883)))) (.fork (.fork (leaf 4325697) (.fork (leaf 129207986053219) (leaf 114908697059465))) (.fork (.fork (leaf 137997098901619) (leaf 58384693)) (.fork (leaf 70927023825015) (leaf 52212482138))))) (.fork (.fork (.fork (leaf 118208171548823) (.fork (leaf 95117218521101) (leaf 631))) (.fork (.fork (leaf 110511187435657) (leaf 437334549187)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4506031) (leaf 4227417))) (.fork (.fork (leaf 141303956250817) (leaf 123709622509721)) (.fork (leaf 18143888236565) (leaf 128107132035209))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 105015642808479))) (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 4473335)))) (.fork (.fork (leaf 58399683) (.fork (leaf 85214097530891) (leaf 119307280507029))) (.fork (.fork (leaf 458543538941) (leaf 136901614297269)) (.fork (leaf 53959077) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 473577759523) (.fork (leaf 101716972740661) (leaf 56908557))) (.fork (.fork (leaf 4424129) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 4497955) (.fork (leaf 58384761) (leaf 140204713140347))) (.fork (.fork (leaf 4243835) (leaf 4555201)) (.fork (leaf 55530505150469) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4506001) (.fork (leaf 57729259741193) (leaf 101716973494325))) (.fork (leaf 593) (.fork (leaf 138003407855771) (leaf 1223161534459014884902752075886)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4506055) (leaf 16079778123998781467))) (.fork (.fork (leaf 136905372803273) (leaf 458812007165)) (.fork (leaf 665) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 141302345244833) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 61026049810471) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 635)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 437603017411) (leaf 68727329169461))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)) (.fork (leaf 106114751783085) (leaf 4243763)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 80823433846787) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767))) (.fork (leaf 56531679) (.fork (leaf 4424161) (leaf 54532587)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 72019286728707) (leaf 138004481663099))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860)) (.fork (leaf 55401045) (leaf 615))))) (.fork (.fork (.fork (leaf 35736342732817) (.fork (leaf 4309361) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 132507192074449) (leaf 141304358772929)) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))) (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 54303183)) (.fork (leaf 4407759) (leaf 58186665)))))) (.fork (.fork (.fork (.fork (leaf 54494462076) (.fork (leaf 457066963705) (leaf 645))) (.fork (leaf 53778831) (.fork (leaf 29140078370853) (leaf 66528440279095)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 57645927) (leaf 40134925950981))) (.fork (.fork (leaf 68725718556749) (leaf 569)) (.fork (leaf 99509627953173) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 46732801122309)) (.fork (leaf 114909770817677) (leaf 54876693)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 137997233119347) (leaf 48934106603603))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 58384717)) (.fork (leaf 140204578857083) (leaf 124808194449539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705812644067) (.fork (leaf 98416693764227) (leaf 55253571))) (.fork (leaf 134702322458677) (.fork (leaf 52822711) (leaf 911196408632676376074215096368)))) (.fork (.fork (leaf 57088803) (.fork (leaf 105015105675311) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 443509318355))))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 58006419) (leaf 4440573))) (.fork (.fork (leaf 4587989) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 140202833862815)))) (.fork (.fork (leaf 4530727) (.fork (leaf 123705863954577) (leaf 106114751766673))) (.fork (.fork (leaf 136904298930377) (leaf 955748349207967563039883952259)) (.fork (leaf 136904835801289) (leaf 16480616639220310139)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (.fork (leaf 120407194820635) (leaf 45631544647683))) (.fork (leaf 46843117578) (.fork (leaf 4260161) (leaf 4588001)))) (.fork (.fork (leaf 114908697059469) (.fork (leaf 4276521) (leaf 58384685))) (.fork (.fork (leaf 130304007577645) (leaf 4522491)) (.fork (leaf 454248047345) (leaf 629))))) (.fork (.fork (.fork (leaf 67627683438675) (.fork (leaf 122608365592731) (leaf 141304224555201))) (.fork (.fork (leaf 138004616012003) (leaf 4473241)) (.fork (leaf 461765157637) (leaf 140200686117039)))) (.fork (.fork (leaf 124802288115811) (.fork (leaf 1188499817268446144018875940960) (leaf 58383297))) (.fork (.fork (leaf 105015105904687) (leaf 66526426882133)) (.fork (leaf 140204578889919) (leaf 15971660945005240323)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 55958169) (leaf 653))) (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 134705544077493)))) (.fork (.fork (leaf 4596271) (.fork (leaf 4571547) (leaf 56892171))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 129207851311203)) (.fork (leaf 990414901474535384244131266576) (leaf 55056939))))) (.fork (.fork (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 58384743))) (.fork (.fork (leaf 139105067163771) (leaf 4596271)) (.fork (leaf 4555235) (leaf 4571537)))) (.fork (.fork (leaf 452368769771) (.fork (leaf 599) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 96218475782191) (leaf 56138415)) (.fork (leaf 136901614280857) (leaf 671)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (.fork (leaf 4505997) (leaf 54122937))) (.fork (leaf 140204444672231) (.fork (leaf 473980461859) (leaf 4440493)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 57731273269289) (leaf 455590388467))) (.fork (.fork (leaf 5218380) (leaf 123710025162911)) (.fork (leaf 53582199) (leaf 4456945))))) (.fork (.fork (.fork (leaf 106113677910169) (.fork (leaf 470758843163) (leaf 89620063739907))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 16476099295160590435)) (.fork (leaf 87421577486363) (leaf 125909315919971)))) (.fork (.fork (leaf 4522465) (.fork (leaf 54680061) (leaf 4301323))) (.fork (.fork (leaf 4407803) (leaf 4309293)) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (leaf 435857973953) (.fork (leaf 4391281) (leaf 122606218076311)))) (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))) (.fork (.fork (leaf 4506089) (leaf 56351433)) (.fork (leaf 106115691372703) (leaf 54335955))))) (.fork (.fork (.fork (leaf 4506063) (.fork (leaf 476799378221) (leaf 70927023808625))) (.fork (.fork (leaf 136904835915977) (leaf 55827081)) (.fork (leaf 43488321625) (leaf 85221614641283)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 123705863905425) (leaf 472369652513))) (.fork (.fork (leaf 68725718491165) (leaf 38655893521)) (.fork (leaf 4538755) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 48185458718) (leaf 127008828055651))) (.fork (leaf 990414902064898750246649135120) (.fork (leaf 55024167) (leaf 1247920940039705221737177612408)))) (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 68727732084845))) (.fork (.fork (leaf 130307497681093) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 4424117))))) (.fork (.fork (.fork (leaf 467805692693) (.fork (leaf 141304358969537) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376)) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399)))) (.fork (.fork (leaf 681) (.fork (leaf 96217938927759) (leaf 124805778268291))) (.fork (.fork (leaf 475322802985) (leaf 105015240155183)) (.fork (leaf 4522493) (leaf 4235779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 66524279119913))) (.fork (leaf 53746059) (.fork (leaf 138005152948451) (leaf 40133315338245)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 4473289))) (.fork (.fork (leaf 102814740209691) (leaf 56711925)) (.fork (leaf 47245819920) (leaf 133606032564323))))) (.fork (.fork (.fork (leaf 137997098901611) (.fork (leaf 141303956185305) (leaf 4506023))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)) (.fork (leaf 4440517) (leaf 66528037642343)))) (.fork (.fork (leaf 42414448713) (.fork (leaf 4522461) (leaf 53401953))) (.fork (.fork (leaf 66528306044981) (leaf 4243789)) (.fork (leaf 1228113899115955196763739390064) (leaf 4456863)))))) (.fork (.fork (.fork (.fork (leaf 141303956119745) (.fork (leaf 757673105447744466510940487698) (leaf 18143888236557))) (.fork (leaf 16512158879041675419) (.fork (leaf 4571545) (leaf 56498907)))) (.fork (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 54483429) (leaf 4522487)) (.fork (leaf 478410187567) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 131403384971311) (.fork (leaf 70926889590897) (leaf 136904835899593))) (.fork (.fork (leaf 55990941) (leaf 35738221977645)) (.fork (leaf 442032743119) (leaf 4440565)))) (.fork (.fork (leaf 57826173) (.fork (leaf 134702322065461) (leaf 466194883345))) (.fork (.fork (leaf 4456897) (leaf 4243813)) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 451160662759) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (leaf 58384765) (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 136904298930389) (leaf 89619526868995))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463)) (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 1104319288916514748262167855166) (.fork (leaf 4456929) (leaf 72020360470531))) (.fork (.fork (leaf 138004481400955) (leaf 4243757)) (.fork (leaf 886434585716887172541300916262) (leaf 51272843340)))) (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 41743278143))) (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 53188935)) (.fork (leaf 4334095) (leaf 822053845287203942044074016780)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (.fork (leaf 57252663) (leaf 141304224751857))) (.fork (leaf 120406925860891) (.fork (leaf 119311039013061) (leaf 16512123694669062235)))) (.fork (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 56335047) (leaf 124801751228515))) (.fork (.fork (leaf 5014111) (leaf 54319569)) (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 4473271) (leaf 29140078338053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 51132995575837))) (.fork (.fork (leaf 99513654517813) (leaf 4505987)) (.fork (leaf 4407707) (leaf 133606166782051))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54893079) (.fork (leaf 132506252353681) (leaf 137997233119339))) (.fork (leaf 4211027) (.fork (leaf 1247918824308831417896466317432) (leaf 4243797)))) (.fork (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 50467438656))) (.fork (.fork (leaf 128108474425541) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 134702322327605))))) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 467671458581) (leaf 131404458745903))) (.fork (.fork (leaf 141304358969585) (leaf 62129722662957)) (.fork (leaf 16404006515675783203) (leaf 460154348287)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 54155709))) (.fork (.fork (leaf 4571565) (leaf 4465183)) (.fork (leaf 53689057392) (leaf 455858856691)))))) (.fork (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 66524816023605))) (.fork (leaf 4555249) (.fork (leaf 123708011454623) (leaf 132504104607917)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 4407683) (leaf 4424137))) (.fork (.fork (leaf 16476112489837125755) (leaf 102814740275227)) (.fork (leaf 56695539) (leaf 4292929))))) (.fork (.fork (.fork (leaf 54712833) (.fork (leaf 4309289) (leaf 137997233135739))) (.fork (.fork (leaf 95118829920301) (leaf 4555259)) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 42280214599) (leaf 4440541))) (.fork (.fork (leaf 53385567) (leaf 67627683438643)) (.fork (leaf 1025081454921766890906921844766) (leaf 141303956250849))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 140200686117023))) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 478275953455) (leaf 7147429601283)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 70927023743041) (leaf 85214097530899))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 101717107974297) (leaf 441898509007))))) (.fork (.fork (.fork (leaf 1238016210762704572061983604852) (.fork (leaf 57809787) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 70926084202577) (leaf 466060649233)) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (.fork (leaf 4473337) (leaf 58384753)) (.fork (leaf 139105067032699) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 50064736314) (.fork (leaf 4588003) (leaf 85222151577731))) (.fork (leaf 55237185) (.fork (leaf 134702859460661) (leaf 40266702889)))) (.fork (.fork (leaf 4374837) (.fork (leaf 139103322218709) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 57072417) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 4538765))))) (.fork (.fork (.fork (leaf 443375084243) (.fork (leaf 62127843434573) (leaf 57990033))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 61027123585067) (leaf 4522453)))) (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 5218508))) (.fork (.fork (leaf 140202833862863) (leaf 4489713)) (.fork (leaf 123705863954585) (leaf 67626072694811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4374835) (.fork (leaf 119311307448473) (leaf 107212249784323))) (.fork (leaf 1218209169838954549289179250796) (.fork (leaf 87421577420827) (leaf 127008827564131)))) (.fork (.fork (leaf 46574649350) (.fork (leaf 4538849) (leaf 4227369))) (.fork (.fork (leaf 4440571) (leaf 4555237)) (.fork (leaf 454113813233) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 625) (.fork (leaf 1178586625400023222798062420060) (leaf 67627817787491))) (.fork (.fork (leaf 141304224686305) (leaf 4424089)) (.fork (leaf 461630923525) (leaf 58219437)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 457335431929) (leaf 4571575))) (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 30239724216359) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (leaf 123708011454617) (.fork (leaf 577) (leaf 4563499))) (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776)))) (.fork (.fork (leaf 133606435217507) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 138005018534011)) (.fork (leaf 125908377215173) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4260209) (.fork (leaf 141304358904033) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 106115557138605) (leaf 46173003905)) (.fork (leaf 443777786579) (leaf 124806046703747)))) (.fork (.fork (leaf 58039191) (.fork (leaf 4268551) (leaf 61027123585063))) (.fork (.fork (leaf 643) (leaf 53762445)) (.fork (leaf 54429248413699) (leaf 138005287166179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57629541) (.fork (leaf 99509896421429) (leaf 4465183))) (.fork (leaf 4506057) (.fork (leaf 140203907735783) (leaf 120406926254107)))) (.fork (.fork (leaf 464584073995) (.fork (leaf 29139004465157) (leaf 4571583))) (.fork (.fork (leaf 47380054034) (leaf 4374849)) (.fork (leaf 125909316690019) (leaf 54843921))))) (.fork (.fork (.fork (leaf 132506252353737) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 58384705) (leaf 34637770743847)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)))) (.fork (.fork (leaf 633) (.fork (leaf 437468783299) (leaf 66528305913909))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)) (.fork (leaf 4571567) (leaf 141303419248833)))))) (.fork (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792))) (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917)))) (.fork (.fork (leaf 56515293) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (.fork (leaf 123709085573321) (leaf 931005867666333557036501762104)) (.fork (leaf 7129) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 85218258296859) (.fork (leaf 458677773053) (leaf 106115288703129))) (.fork (.fork (leaf 33538661785629) (leaf 980510172086854270676569718796)) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 4407779))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4555257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [120139825651574157971476,984185451792022408108281878,120139825651606370488344,8151543455005983469011308597,293691324573025657984432313730917140805674176589,64095750325580225478420028559446,3961659608259595000986059673688,64313627772494452406802274422873,127596536630518583394,116292382422731106390115,8451416384296620163979120742,8448998237509485726276882537,8451416384296690532723298411,559878120757257931113495510918467723,293691575020847711795141422774628210587077808273,147384471708,122368679916897112228,8151540208379026496130224293,8313575523995877288760840367,3822993396831870252159535780016,4476666848432160529054060122290,4476666847251496850742610890931,4476647504438383016675815592116,36775956661,38923702454,43219194039,44830003384,45366939833,49125494970,51273240763,51810177212,52884050109,53420986558,53957923007,55568732353,56105668802,56642605251,57179541700,58253414597,59327287494,62548906183,64159715528,64696651977,66307461322,66844397771,68992143564,170744811725,65205646986681122304280148152526,1895449268431,1901354979536,1907260625105,127989809984170758355,15624128417435870,15575371702440159,1038482444534174224814306,8451416384314775299976958206,303476245283290184458277123,64095780548725715844149396214020,1761687081231,534384122154074030099481116688617747,120540664085,122688147735,150605435160,148996395289,133428187421,149531693343,64095819234351943512282986811680,54766539042,36347989616469660874584916725633317,129132171559,35846829956313368569079710816250381755060521,146526066145070976717720180980714884182208438309169,121467608145554379063,117432083801528930628,121503834853592469830,1344012992422486294958008871585589908982561201649193298,252573684006177816238196290913606439251,2463393257442783282781575497708329298726479858864483,8153984033592630577723019622,4482700129461215894136961126892461298024,8560440773122258826367439213,106551312390378294972782,148461097327,146850484592,1840079802737,959924146214113622600290675,36445705652742535466751945144649026312966520,36565485045898705805891053006465008723399033,3644632100508856551023087980922,328339924373105307060460657119346495867,15324652449206658,15271869448294787,1797660381574,1803565961607,15320253865824648,1031704150026294503215503,145237709203,1798198038933,311057201673539447808240220712296157596,150605697437,148997968286,126769088193474859424,567164715057864448183450861143331235,1846523040164,1852427899302,121503641340619854247,1834710438312,15478992077164974,1028742545615871454319025,1025495918658898573234610,1022249291701925692150195,15223485031092660,14682447462109623,8451718616184010128357429689,337644682622688423273093138116352283066,121467801659600867771,15474204284391868,15421421283807677,148459786691,123125328636371276228,15131114779873733,69235813989854400959545846600135,119089606531404501448,126764729727234609609,38682501290526603175637321275183071092642255,4721985020816235739213540194724495856083,32129357318943664109058115315831252,3268289863133344097525284803029,70581075010332554258768285503961,1051739546661867618931165,8480437402727610269727560158,567179788214572678761046820105851366,147386044903,4615343940339763719919879950824,225985959985051634747715398348646781418,1051739511868956834992620,563595038786295250036906746251448819,15025548778312180,15175076990783989,15570967213478391,576414167304315092601760240004043263]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2454471483892913485056362410403554625543976654534735067689120262814314754327134278702880384607751174856383837282572562639460950652191367728822438212468089031547565764304834649280161464908369682663540161147109942589733464073758255295911770806495035104901264539327458016230953501288271974185012023713900680519512417951547397247817712325859519688334430328210022604011067577320129650880010836547877716223316747678201425254080401146019987092546042731570190057781986760857222641525485378998027441463749372363394628358690976009510289011336431006441422255765321001468745973848913492791498689250275472614473361704964693742434981763045211449827593763140972681738311969625142163281069713943453220671204939154065401522794338626920486266931120993698193483906904286067624673989160154968974879826315288910978693272191284773888786706495793128408478800495499102070950456098507087787721538627202518423337252562790666782065953805120618329943137536435561126803688201835975451195316689448623491051341624657765441900587202260655708690447205728146084439664743180767884927373779832281380757582999589618843722690656905493841678288358440664256442550400990181855454363993843905415594949693726207058953982457976618632634782258648131042938471868865566354108951670500446373992288855888130706276949639175711901923565661801373536342026026517986275198426307458523211349239451775197230021961803821487865755158782410837195284213904434672772129825695735495282548687334988640683612066676234127512806921860338939957945024027349400174901160210376778377604994193948930393159588656914879682859498239259480059182893967393560338595349845117614124485350405844412171029871459651958438333786374291259967862422869987984607363529255280043225392409877364924197819676606888084240342223715541238654640520849370856667440235056680680096985054343239410455645573853617814218393588744791769097041479526378204970188646313471138264127909022446480238401658969884701235891217263166594977943645146793275500611361310399164633427933181444956405267567335157500444498830383137517299302472528244474313344103897375738357394683980138676504653066672377788867474546670654171888843662731262781752165230083074527085989607819094924120539509705616634923167529118307768445092925278875154662029072548067448718246662510606290021747949335487889496769602261201474881198919268995560249415751377198048544040917299789013399477488618558461682051977343434759563840201711862255997304378107627655510725755637714346734843943992755344823463154166002385962213881027800407150388974845205247901980639694867610601641947738058616929079456842137301183101899061432326191547294195905404664884802336141737486980754986604508315318786447670346540176192147953588988038807121887938288872394340706429154754023049370019939654777680275603405765483269291417348345902399383009499685537045674793320791590601157956859260402274642911182026876398279917269350355458369316216488702662145535553177619162703405926629650810598359091893303589118355155773570168143351714077563536661902310152937255904080983501763083448388160027130482264753410759404381141487757646639271913666392083522561139061326957052341702479814058940024626379362751896041497896677274787690532126291036387861836163620941466151203784579154517143833145720336692586607379450129714903011869674602391854945661877181523188485830142539157807245954876134621993517098107929843735362790959692763254201065914478438771458346)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [129132630532,2462637529789495477024555135287505791051765194527251,14928779943711254,122296565148254540311,127161046494980149785,1051739115552189626389018,8398524109233535368553402907,8345329897430965788102201884,126372767029025149469,8371927150906203168004215326,299636857867261450988403533979826810978643841567,300618112434068281346692767239798214518072513056,27585295333006009325259093646643745,38682441475266792854423040603865357403099691,128386126751916298814,8451413137669663191098036819,38944454999495923014058473184825954,1041729071504341245629034,121503834854666343020,126764681347112178285,123918058929422537327,4971874301383395579727426818672,124314230557874655857,8451413137669733559842214514,121936281575574475379,150607008372,127161042247548441205,3367337155829698736964179202678,68800059097207241285037682954872,69235813985132034476676201386633,8533844405090736984523903629,1870148244110,41945271053836209382297112546185872,285804709538530755002259443106017907345,15122317612913298,69235813985132070505473220350612,271180767299596173564473761249782141590,70581075010332608579074835452570,225985960004830868458990729612585734811,15623750214062753,271179793743935201531046476141237637801,145237971627,14981562944295597,35536663516926800410117125085893294,69235813991036703948119510979258,4736615763168766612058005986942802563773,4692738435204877347167925724912848835262,120540926655,4391827956366854029754321844797257650881,133427139266,36347989611633514874268630997832388,135576195781,141476008646,69235815202176403069772645077704,69235818830280045900932190638795,4498792517521652513444419076240152007382,147387618007,36348306535165232635871158169146075,200237143608161020100471015685572772423222267712226,14590089022247651,2439313500914829728055489241521398810153702,43893531317140859200334999466349288,303082401606292808860307489078749958890,297767761025218769955777777254577214189,15623756119839470,121900248380509000431,4446932103659464068746516370161,82949852973047826185738552011429001487106198213363,244597423456874819511909412645270721268,334986226591506927531424716490396046070,46710264567,148457951992,115708826361,14827588903342842,127596536656289436415,65232436795388000855261361050369,297767842154864438117377160818364814084,38050785728366271037101402263578900571460366,2463368236006670531422410694632427387264870148838160,1822360900369,1038482426519775446143764,36347989618887512621907166960292630,24015571421208787734643801228251930,1798197318427,122296560900822831900,166443529604982622916094648811481868727245003699544586818339,1051739561584473791107876,301819652241779611036573086726936753154423886645,576495316749756603471949587488772918,4646336825053666954309271387596708221751,14179337922351928,1864239780668,8451390411280832438460289867,64578777929998067599363836842830,1845984662352,1038482372476579113145169,196739374185455023465907422772568724310,1845986104151,1857798706031,4615764905906974142465186883879851627505,21073691100034519836186796518321587325971153909720066702264495677279544840853914087139140609438357436240209708699405365908475,140938351612,42269611266746657269405941041075198,117432079554097222655]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 474728269424331691735601999588494869503250446575953391874652919997316248986236930792651656373926501771480495756966187960970856948946559795730566855110493668372413441710362782001184794867628473568714732538096142370321829265172906432393458050093961752846525841760748580697841373314526784744027653737661160961149257569672232261071853310955481808928459924770115227585335232868508277488339750784405567781322829742647942222151037566478721890589866325481840165142932714572871317957611616715177172990978453225818650384760232047987277610173437022165625068917134729358690245742731935220617783626066134727582927033125887347797489209129057418026392102543166533380397492790443144408215054294392373581634019160408339947120401614508573199510657545487291695334529041080554497681296541270183277611746700112985999814641385968833591550674738113150035173211539121923619296078473529755132527632111770024202820217865871611901876315175530892491991778895067715199383715414645640647175071201681257087225790127187987959040138878467710120367369917319311476407247676513469629517086811913433007258708394835928556636888351621558540775303064312947043212125107444837844972040787330100332789321686400223089908020870259715395856873468379216561981007351614321932562595638270984719759666654241423549916279919460502030974358110359296524412114720559603260676283783725991609653471892661201909341786348236913456353267447572086697686917798304550296012729783342572011828127642731385458046725125975499566055776337374815908493616795370239752056711892529580918339520712588254717482847214690872451534740438025610480549700008473294936470661823787526499402428130188327633547634398369240996486044502532020904557796240331538890161568792988453346995518604752120460799938146426256499937875844429612089512782030299127796447137002872326998994131721019781138809679346099944310066115752146317046679017201373323810343110624679376208626990866631512125610325461433361236058502601821169647359038139341153434230434706573871188712592824555621926871684398974431070588406996407418048787184131182826445858626373573191132716166782823931494553293745663968222613161905908845201541510179405100902126458554820939633275400194021819822246820300928350352925279147042103993046321414391954359741506717910285545507049763673904380591705193723453890074942430173794570296292123437463100117108813845669251645814498639598306365280585674045235013727088763951742109938502106640140522235334295740880283865156046495392611882039288717618657692622415842739442692891520257519193073453326557987039944470679200091263293426866540144304369791086116465490045386116447837438995703944474748730941630093317776341938476113888865060153646732557880623563178846185212260797408314911314688130329225291052422111076948705112702369682016301902158631473226066432036539519631026532421173785011150262417771159872486457730997940235140282865889230726412979996008523793979140023050768631978622731592380296311213554434284276599493704559753137896264592423759158089411252569565476004835347552692225799607338839071260680329975265574481399497725604102047666911213278002752857274508195321501737605397360922580031667993089428160600642728261597754318509473153887428377582471430428590694636178284827376446883570)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [271180036934751020713509114522490377217,244597423456874819511891398246761239554,1031694024579704590013445,133425566726,91502350277369949736028599483954498310119291525400208321976783790511124,36843219267795362675362925625846765180785700,718427442524481868428470179125050359961154884396815402,244597423595527730689330853911855600683,294727840996220448749187999027135463502643303470,8451637450077511537241461812,294727710327791551108818029091286209703650104386,64551381168808963453445864526919,4991683760158820886944415487048,6384875891074978738000994507297775034817111630342965444481919513210881411486806,2463369707855853634443538035989833382056729543545943,20317595177274825520098083668578875383694102652409451614,128386078372599272546,20317595177631637443274573638843446876056476436505138282,2479444441692540809693071748245313149370074449155208,2463370778291623163913448829704310469178081830605968,4575714142308998702820921644205,5358039045545741793034449818799,147385455792,559878120757249813249022404493907128,20317618562014646660897754868065341828947164715521512647,2177967339659789561440058879420840522781899,4338039321449963725856814863564,4337971620718603565688125330637,274454940333379726998607060,421294367103650763676086441013646765377083013492206781189237249245,148459984094,123918058931033347296,4912455596463784758257938601185,36348613544293647100473241506714851,303467979844908465599124712,69235813991036703948121926898921,8451637449356935600889205994,38682441475266792854423040459743572257477867,4437010450196026847613479064812,24015571421208787734648200348603629,36347989611633514874268630997570798,3644650234838908657026756777199,40891873363221060489675868710016241,37970849813664483375029323816408306,36348603640773775629367404450026739,36997363477330665144080504037938420,24015403004543931401038843736167669,36348613544294975356118540873143542,212686865177129277677183714539995567351,36348613544294089912409603643020536,38620193939783666787487944146785530,3961659608259324778411347678459,4912437462133768681051288769788,4516285764802221305012859180285,236621000826574076888484617188686304511,3644650234838908665829292250368,3644650234838872628229737813249,3644650234838908665822849799426,332327446071478709594743429250420479235,4991683760158784831759117456644,4991683760158820886948710454533,3723878398533908756920509666567,4516285765982939033117445461256,4516285765982939033117443495177,4516266421989107470946063881482,4516285765982939033116906624267,4516285765982812925730270483724,4635142516864261006841076126989,4991675297235325671585865274638,3406956073380423191234962265359,4833208089955706870690890388752,4833217762395335503453114078481,327010534009101211001715308070612407570,3961620920271913868842934474003,3961659608259595000986596545812,4575714140242945341170752361749,4912455596463820795857493038358,4912455596463820787054957565207,4912455596463820795857494086936,4912455596463820795851050587417,3367337155829644687171580990746,27585315112239720600590357585597723,17886482683724484462611117558742764188945847580,24443010694355593273983278281930270071191999773,10125714474249002219938788087332641783094023454,24442929023264137740714336674593275479185659167,1367954215628293306848358864592994739488123484989822248,1762224018729,1810011362602,1810548299051,1834173502764,1881960846637,1894310384942,5486784809631421341623958738223,44785719597174923942692205560665392,44461201043516497215909049540089137,44947978874004137306083783570953522,44461379309302662587322272380753203,43812421430149504133847051557016884,45434994447018386152554990564087093,44786076203709068153779755927016758,44461557650050641426996599906440503,578212002633638396551788109022762296,578212081861802091551879200240178489,4736722380576216223084564762222084166970,38803245693227757678421519636638503999542587,2918428407213271075427887035313955492238652,146312172861,146312959294,5397653126802873961831221794112,44217812128272677170821682524656962,44217990394058842542234905365321028,44218069622222537542325996582737222,44218049870799285927118155486926152,44218168734806821381909232891008330,64551321932919595932099828454733,7883151592712914041070687568,139865724241,139865789778,139865986387,139866051924,2836760639152245844196677129530331121489238,42269690494910352269497032258491736,42269789607494636109080268566762842,138792244571,43893293574614250444038526504080733,43893333193531506056603218662593887,43893650181148394655126076870432097,150606419298,150606681443,150606943588,5556109451831402637018309694822,45515886342906384077954306606962024,45516064608692549449367529447626090,144160363883,43567764709544059176629656340796781,147387094382,147387553135,5437267208060006130627993769329,44542568424457712653901311507502451,148458673524,148458935669,148459656566,148459722103,148460836216,148461032825,5476881289317138299424765744507,44867027501375695995801217406473597,44867086978116139380684467528078719,148998231424,45029346254945352744076045538366850,45029465118952888198867122942449028,142012093829,142014453126,42918648374063510722972253082228104,4482841781572202090898263411151802996105,125539552712201344395,126332283006326478220,69235813992955435547764557419919,167520751250841859382268319377822649114491340833369404577169,167520763223463272397027683758400368558027645468889357325715,123125328637445150101,11245419126557700415155832441857831637219196677773053573502836250009,127989809983096886682,8615846824533484254498002331,118693294010553800092,119053577582696928670,123125280256248845728,1363491687994654563506839062950099291920629539451988656502445475,36843219267795729181776880734129774940722599,36843219267795768795858137866298572786439595,168599646070543564660691642255803045945063390128666589631917,554523564621892117937061686239761839,554523564621893003380777224298436017,169678558849177389461254011704650021940939896377243703809459,124710789224084608436,125539504332078912950,4586521565243464228630873813984763254201,125503519518209742266,125539552713275217339,4601143073207005451210001295472451392958,4586521565253371375722615702271308928449,8424816474508384708024341956,127125013299914675654,127989761602974455239,8533633080181671171888518601,121467801658526995915,119053577583770801613,119089610778836276687,120710959421247788496,35977481770104450542845645762856848493483473,7991968198422224904444122579,4453598765664926688139461968050586981845,165313915777686106574238527095725477236198036266282272265687,298786750894781312776087301023970678516867601883,3049092192575986951805936803254530428999133,2967424424514961720574726897470906058249696,2989202495997901782236382872346539223782883,3010980567480841843898038847222172389316070,3021869603222311874728866834659988972082665,4476666850645769824497083454955,4476666850645913948481252333037,4476665639506340921022762554863,368212706992155906232803714149001893361,372865004977403111787967038859983099380,367548092994263448296351810618861721079,27422946894268903300566948704785913,38620203875944978200125131056846331,40080557174451331428278888808519164,36348613544294975410179332346222078,296438452474209290586869103104937104895]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 7936112393317499818404400136123158440258725194589661928959599364666365089832494022140276301655199011411233015352135653662133134715157535882813651695810004830405198989801334860013904786021964383147190984364962623873941540635065608462621956131103978323794932401093093288412199899313309543406582182239798962423050410959626845140427769794022887395223756821808643182280558225929965089159241387781696665595151775080535886184416870884804807164546141754173379223294942212837740213188673853499962341365360588970244509442601388908659204642227735886417006060269214507348531943714705013851687968710112953916893411294180810275002298586436391771874346106893974028349896990423756863465629244327013646526040290964003146150849173903214990567847724709835216888927521306054798459033445718448221405654505182375052950485954366671987021263598348868462974865108501316688383106020937262181950663270124937666263402773287938958210470474198394678029489115355628183562842147531513184394166939763499640003612692100404228766296307631440649106413421996423348765513703411667218503747121016871055079210124762342308645560647080786278355662763068156592858678249365624238267071290827516931965636759926807113792133689590839917191997772431849090777664115456070697193029212194207018037701261494167831843445232061762560077377398820200262146604714212699191129826231756962864490064143547636452487381316881964982629142948746187886355640496425700229256728711558168366992718369895949739780683674657472516754556694110240557995032342400320462316510789906916900138455189894932262222418230286644297351097783760438461152690185158444408479272395158279209200055389504110209453558755252598945620265238944314829867503956626182056793476864083576178518642914943297651584769381793929559804169511777982009800988373627113885562473679317084330784714463540870511450186555316821308617240786479471749932410933063636415477953907865182146171471819409916918514757792357673347024156210370052542397552773626604434751297486497776850693119808439287669549622769236108597935348867234773959194056571114350015846093707013859075344094623649666970341479756487862815598878037943792327757287865694318886296217302348874132122871453344633319537879502551994441928272764521016612236395139478096898712039157388945927690552581951557465852014759172843475188558688203527425272111198551294710531240317164504902079490426661571821316890337791619734907434452242475496792328167339642901326888164672244826770853136208849082033256765080628387653420988279847625794694990222004445756360294525712139707766604490254483089413230560729118313398672489849661276751951497355470310655688134214333415482956649824637408911054722117116381157369385191585276186136957112016096725316244390351540203995910832586780941742644889471552853456484379600205945119526701296104255751266001467458823914264549908818088605293854157628299593633830733938444661460132051236352701782664803042220594738707829982976942496972174935415375301167254143518515476223427416598770334383119753267362226779189212304839620892894171663547064474167355501012121119132789887820214148087470979233415260375739646549004722240364191564158878706993920075640192849762043293650828699901454076008050872158726105652855840003272657225439973068481043010596600598932646157828212069826308091205074687397647573496963726525619004097339269497199746665063883334959146465349096670313292132506120806220338983951528029740136704432727327720685943879458173420420562931380757943920105642491850131929541658282885241969838628928862307514921452640514826147285447673432893369034111278977610573350406557822774518183631083002536414900146299528772225908179554389474816020850587362409995236543196707954712556219159963415664855118263893418658945699555097212215932031942869723822170077138142)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36186334530543126292342419812619776,36348613544294975356125141701498370,36348613544294975410179333151954436,34238985495088146722386423364818438,25962752021863695240988312292726280,26773998937976510772478590708946441,36835133924361464179372770690438667,40729594281769365617581106337093133,40729594281769217737377141439010318,36348603679460730076663035773031952,3005544026357473576047363135114132470994450,3049100169323353699370675084865398802060820,2967429742643968674291387691840130201851415,2967429742644047912125308513112351477241370,2967432401262328468139465179081774431311389,346278578495595070196581451335937365536,2836744687442572381413774947629590805648931,356912402461874397179811907818180122150,29856826167367814509814035403675176,51427535046832368612803519966610141151365862663715139806041641,2447661063330048512720323292452462393123468067575343,4331965722258202627208587964369940354618,69909253375505328485190044751422,8533844406189608695457748544,576495772311708179106422151288788545,69691375927705657841269740213826,29856826158901496777631729706243651,37212347222892514637212996701470864545584708,1051738321682768973370956,8478009210553279853588747857,2554350861391875654152300898329884454935702467024471,567164715056655078543100153860986458,64551342483182735785312273929819,4601143073207005451210001302069521159775,4601143073197098295116248308012542858848,8615847119681389467405227619,68344497162750221343874805241446,220668398816215579109637179361285019240,29856974733472189069246165476152939,20712691683681288678605502661463685650860123756666394223,565232676908339335781865885956937355,36711272118320581805234073710489597460453008,118693197253530556049,1051739150345117590460051,8315993670693051880072976023,8534839054684247048303482523,11317822934017877740000926671408590366481162901375874621549341415068,1017796322570415817121887926671541647163846713623549597,11314532928136110214051392461373420556856526587920737897396276663967,68297809619693227273477345739917149872511682560794400573724328,70580908382810644895949970020011,1390408047244810152659487151191967752863607793109952377965876914,4722649634814009722271933780220228703924,559878120758468183801602772959041210,1393962083591657975272665940582864705296060,359576782283967649014792691971842217662,298786750894781799593531869921193022049281185471,212686864563100137711684613937781184192,559878120776602071095822210579633857,297767842768886324823196557418796848834,8425041082045989695397926595,44217574414771062262949809348253381,8424816769656296485252339398,8478009210553350222332925641,2528404746543126057452895190141308630528548189345482,771894371747635569340088828707467813796455296419388605271695101884847199949,4601143073197098299838614790882188072655,529029348126754341461529853155186384,4333299087964585534618404165182371763922,1041729107541934894618326,1048517509358860717889239,69909257002875335211928843458265,294817087559744044178730406011473576973830297321,576495772315336434556851234006439658,8507248038050211569595913965,38803245693227757678421519348375142498997998,8507248038050141200851736304,38803245693227757678420338630653635521320690,1051739150345126180394740,52814989878483836185801756122929566613480960766560275300179606117955877568874911491,567244099596145945448374876422084358,124710595710038120200,567245862637950685594807562069448470,8533844848983537250784548633,161562561265188049732697185686776405361685330871850929067802,11098592596102721767379180315834132978034172165337971739069371225887,38067225435891838160488710591369944214869800,51297048954964733544243685915141907425821370901926183700003741768043585782243497774,2529427459355003072871142133728968144494813825046325,69909260629505039838295317288760,4692071856823952525224060317288225380163,45516262685144644944033761224300356,1508699382626204477849620033423121819631508835466483525,96426287552760178590083887088643480094873751137565415362533191,36348613544294089912407404619765580,6262785655010401446158420822477384387749217715785325763351961292373838228723542,570911811031784087508575155484432215,10750195240802875717239515895265346205591377755,169771786694045949694707120557533345759162259504611422803814,2613538739826811746591923024111490684688231,38803245692984348953718776250015560152553323,12163081967999850336542616367382368393295938995020054828921,32535520538808461316423058459727738,570911811031784087796875900380321662,20721706229928632765812130540169904250718734267704579976,38803245692984348953718776105847593370556299,570911811031785120832558426624694156,2967432401262328474184832146917868686907278,567244535244654301776144273539667855,570911811031785120832488057880516498,570911811031784087796805531636144022,169727544829688739338304339096919094338902325169313791711127,343615903852027070285589506895770359711,70581019603985004606720223254436,125909637029,570977825789833797331625842996746150,303082401695424491688854906256226359208,8533845291507447745933612970,70581019604872646338391249360812,4763902791749539125270043695021,2918428407213271075427886747050593991694254,169727556802310152353063703477496813782438629804833744459699,4736718648513749867438674265843366762421,4446990141692481774895867893688,70581019604872646303198287337402,169727562788620858860443385667785673504206782122593720833980,317868653718875396469029431593271702896078854080,93319105800649903660095609490057964486009644232054775473351686413719495,14807074986458034613059872911282526647524816765592331982352722184928156071978204961521510078102057242630103,28200909084986563847793231670068585859507086208691267866150375781531013724902889400819481941982,29858252277920587064887309510350816,420226988695445593516060241667119911311842750941617140650188032994084218754461083998182,4736712725743140097447671196215941437415,36347989610424589072672802137446376,90303078598085995632721248341554668179359770436418747811121336738846697,196734100451948944288822888312251553770,1393934830928694497194470562658971675924461,82950254386465388151356830458272671263533446567924,52141846325035757500506058237984444267492533044336815061947693129739021509388769275,9501211930951250987515362522512777601813846015]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 29157950825829100706282046233006978763277583360735204101946756729458920572022355802119284742445332736531892063148466246196911752680025726137087826954515465382935904244221941704532177038190722199095627030524747635148462621360327802807675816039118104537951771330487478331878675973837007539714676202452743167701043509449045932374089877634940989676596123494927264560849136234498104910579157054026800900331494761465102587842424080141603885432734250083530539061757736263008091169322718634904931568978887058114758805075766876146916951380064614797902023476880565245283664729827762156485633082593168733090809648365661122969798168175133082559378276623611296777980924237875418183810316473065593865391187424238646173825320154421482429249693497701366737552699372917271394117249290807114496721928372349196090734523058115988751484850196589697870573471114156077144829657400001544678078214572690892372699888695333585756062762924982686474211361886723510983590367980765382846481773912943829985391937343522013059793724217213978838561917301052305659020974222834714156976480265022300314968060747444197011484422271038365306487487032324623524008217801082546686265932760064011075787321827520253067961955284363855010616313269103111812109966745529608196324223988080423560698500568551948056259755990377675164587439227146082589003102940702967564190965224006867487097484228917674330985842767061479187210183835957955669361680813754492665890057106436166721446180059426554272277479954676832776837384943300671635628460341664509953827092046242300263768997565277598066326826171777584015064384154126192999069154833196007622045947481891869707817234426079638249169585161349561490112569371266475270472837209230186400821111380846543624746815437569731598191389229040170567761315087394692134924328271353627243976673335040408654717275686906796851079346181303834621439380523683147161158880128495357865278852380473041596930761328214265223027811375787092116776973493584547623247183546180308528254635249677209616052210211340480659388192426885784681826335616580574392171117293421434129262490149845883877159599878613944994187139935297327096858303427860176379162502598618401265461742456435608466585061431176305315662900499970594421400432172320448572533544701951106460622388908799137671656575042403865038759496403491254864943880790262646384109518225442163947133642928512737258809896416472697653848764491595489612079880193312202603574187727384504363418784827613064024914903969786963436125531903507296165367449371417145448762979962830067094009122965275335755966792262828778656705125106348629532364285552743995999230584754839123787032182666543141920190204826806103159543446086963209676231632767612758939856732611198376329351561856040794141225311837710959919957341000636338690537435998142611550808117951805917318719971332257218218828191544299846384515525548182415407038009126352059366569795126892127064657716860823484286753524053623250431735770964448885492372066171858856319921446048861222841790456707558727990275843391318243451725896997782838516966655223897464309422410462364989695674807841048491077525723009712935388410424873738416130153530726907396970763135354371065591891478157548955059776088447684698620825475077998396758942786552542149714832767674909062579025673649009886636273359238016533992839485794494760454906694383522894146816033060836602300882458516873408723596215907970040166844892210963430073473548506158088940)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [28013431651555355205256070597527800018518235262952324655474355915413475967536466964792259745793,169926008843429783985468736827380986996775216042520323065492004489193396282522599265716447112144880245596745743467887139101972825,679528484469175005624969197041256467855671420168968538,112491940957224730096798499366592459399173288020011601360492894,169727556802310152353063703477496813782438629804833744460134,528804409455347000355622547974363495,550772566648874079226164017196013928,7880733741073656191928867177,49963293251956032347247901558290680629968532460450509769737011763783053374430222705,4736713943064097238368702820807143463291,11728915249166906765158009830180593462952454836966062743467095366012,13364115483219860928190847738488077443898493451582880520573,313862054662939795986257278021062068255519807878,8615847119681118952646285705,291119349327285688964126331932235635082,271180767418438420582623331999615293836,12114131904622434874249428088745404909941162363805573257613,91502378253558674007511026851536985221540455978589593969249418379106705,8589250751613829999698680218,91513153019007539787221740366607942450246671254286475239800336409532834,1050918240397665323968698072262045245643172,578199039156478248738738522048010661,578199039156478248756772711766792622,2836710126865199154669524838850506661435823,8615833542823565050775148977,2480459036722801457340908011232821458259141770451378,169747532534712554903810371688010251121859073687205542205877,2529435344572749244123087482924171960835520731126203,123125231877737224636,8369199392813455729671117252,8451637450077722649916709325,69909260629505039908664060516817,24015403003335005581428613681813973,6101535240999491938721075782336184732541136665875595900965004644419061335923158,21522454085413361508115901499318283282666250919530135077045413385217086047741549323607827601431874231034053880417795786421918764141424973482924525,11419293828651806340417814676939904665444063726,11107083394542825270492648940867876836627978736,428542498488615460398569783890365117159864829380699753226550824749794389646314197785077,69907498015659915682935819311610,69235817621356081910089396623870,4736608313651654525525170437167141460479]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 767385488932472905491527789678568091680864050180668004148945156826040798541958284181089149589001344693749069357870192703425538139475355956330043657849312675142589001205913166358240145208667728576791690688668111794253161556203649433271802387378122613106805137640422683521645721565461080323789211663398378119552724649440587194971372027370817048246828693304398787826630268113431200042346896650085947171742696433643098084972336317113333331073888273994504514026491577323051185597914944896707714218792541420571597168462749051241605490616590051942303176570731256751849773178895300742056471633193974504623695800381089970041428884340723276488411395749233104255380977297767147954202188110995293360710780670330073073169028160208416450328350737047199169346044869459601461024977309832641277597740524187305006103335380441370463933481726317797022432201107036910524654573009034772082960983829292647724916352384261057274923820631416892306116672404298710063816086815849014727567317726479729958919427259585606480568450204716275581181096004545977759722599021588951294355451698875647752462022556720822685870349163565306511490347803246217221598905528457341883451006495122968831674117227680856851604745027621443373988137708954060198357079618975368302518351662054647966681865740162989794726344692435367569719429224603018145752167939376988366071167807954971373277400039293440454331570188953964172656224630784239664772668397723358109786747915076282828084331744395930166085620389307956769790037177216272709767376524083040111614605904533832500563853269168732721983496798362213696075141069712907048542468869279825009523469669193727130996741608599114535477160551622673817114123004915440373479040190107585663435390387841999864712091220156172859820822329376473840755396869099174068272078823967552473079951703177008557209486619762153315841181903309898054336943132361534332804283682957742821120140795520463170679591252217816212984628845852564823272964959353349474436093230981229458670854551734281171376004017963271034207684706119678184833222130842616156188197754939095227855522963580494527142181790452170767164749725425864345377312497291589370457440608270575132288301175797956874170047984161904295417931018609520523661776494213106579040738190506458533516712746994574637737075334528336064582522812431851220580462963347523306322299792753619604683578940378464792079028629531794385239326613706016495682936920703702513323274361798215622248637117019010906065535658109237973822355849711967571163865305453875996876223002907472262532760059638590849884362664557649560890849297628183322626902635531201791345522526165654836830208570117763703886536664422272792481484294260089936215103577612277465793260938159019847692386009857919072731719223443924190188147926780335832349864942655277841596741035859949377802860949549668760103758809178210815676142691818402848116288500675070655479879691374716230532280680801474563818491992459325129852041554347480837880039078175682507320116270202)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [70580937397031036222988394535426,70580937397474190655024633321988,38433020481921093389480999546812918937983496,38437497986424894810890470130629307457903114,11692714148979408997656438793142765445119098272772154765362150677006,70580937397621764607614309734932,4736714104946993145761260024629029116437,3500081047454166051864177099417479291116031835835441056708631809338571475113174989667408411,4542522855228540067276508693937036466716,528804429267223776993679060678842909,896850608443695929128873394165444368976815542605338932625924594228,1611646414705067259925906772037199222577717,1807715524806556623569712538094175615588919,36961719940942537676195388372331602817161787,766329988865945770550812993391944846156845737807977022,8507037007568299095548762702,1390407900146198356336613260520079419589337682110453800283249236,1017796322570415815792254203466390226587223114773535317,578199712603116866558250497722915435,559496259104379216968107783702598391544591168555710265973696207474,25962752021862662169265993644677753,3442486681920069519615784455109480689127248054880439953477722566292169157250347955470310010,4391782523769341850012572202954376977021,2604344396587716347756015595432078833941002851883647,70581019603987148333339675499139,21332282148376205239172555490542454286806323231849847504,4736724327786591513478630894235364530897,6686593394374319107856340343258615286546554448590139495991411263970186,314449995132251376390604707761163064901446136943541819039451445043000127399809653142089633062316728230483080119894513501614971475709762493,27467506010929755770464850384908486163839556022809653728847764142519743708556112807371617704907,3609991063038059627654197350696950535708358839368524688874221363430433182381241667477799967798873554065167104151358265684504658122238951620047587807381306647008790359826949833071595,177965406635124056592686282684441792747443492540341659292970893493293780257759335077053750829885663726297020440981162761582215129293573430114477251583]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 84312241143916527479541937368642054470538406894279886324384098937096264275438693631556285496150238267084219272808756864313771368060185057211296759514918836389393196153443310854349123960131562835684419012690145062295752168558662442207162794661055253003656837454829863769395325177362561606349527322516240129469823353875191159316116042307361106627923934952588404907508390624589685815801725073220100351189084319767023428989973541613871795683852788555976836783208894171999105695918819632191677235525419686125597033962291618970139656400548066315342191678127161486330581044368877974885285925858239565822082731362105861756815672855721282642624947809133423594996117851585450482576530339275849004425532367504507763325919158015349151170789665643158611091207635423819770365252771515746448165402727868371792331224232139429804940058922279182471537261366802098823935075293212288129418027027760934129669430079565123505550208487743709066618372179775872484889274261854430639255674548738033323624644424120827216676330709056644128023069144078312700768616040095884319789407398072393807198333583672436607388235643745056351258800704489744701912783586973345457693610578793362611671356292224171669760796108491426254353812953904335213223317225894577010617798652971530149576607515003912808669002695068221022456379456495197067123840575995545268766143733858945152116041802411430243904513958644746045545331572271552624479296818138348452692072682530685731747187173831145657084524774693297944136632245605106737366957054508643573937515275451015913815737797616935403682578338619366623340126644327285447491638793510440217679432341918887079489458696220432264456441000187751614356106891392608634228404177321818254896887113254742516953358766093509968743674102236281739258982687259586523354049376768949772874485529572380423240378458331946321155477807250498215952469606985234394233087238544193073014734896196179089454230204668519570137628528614055043758799383824528974957751965349870902718765293478117932104511835361352655731102828447600552331131155518531105743344229238796137268124872651758309862197497142173052647595370728331614159866437340916955427992585487402070101545818378269477237691459680200689082577297518673026976932326463420244327119199158714681017663043791338412971109128759703599953275766240974537145085391549065804990207209114068478659799539390838469830060104832330700471007739112812401146283617362039494621152476730377352664759918860632147910894791181778714362425310832943302063809597555945560857037600539247515504477961184072612946075662643252316705056843842221444582864103337314115720400106742478868352663116687378695878142889742362036657001496944764553671793475256632732968696376882821588566305401201864438995997812794961146396184495808991439104984724546204930516816097435721366905668017574303731301363245699140534660285848902873053716243227723077561084520365636557697996537591544762115535496904289140104784513862668)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [40242836255903469238386615511424051,18198584218169183182351235154425293858516245578,1508699382626204477848403088846902719406072000389323887,4685670064870288616278837736861800651003392142161408032302775927793845224760227435394091155205579863493551382343668203645091028218,8615837084598515163938790651,554506273035526762797588609878531325,4731700714089091204766923268414038532089890562405126316138782950638908774048713624026181048709575518416935351967093088447952428287,4762839094442987074771954287083614179149967736591475818691967047491514384439108833659930761278127867194396288418319788717516102914,169926008843419933483919649406301628125766259511731845817666923036379129543371888417543997875880589835343328184241819758752800007,8451637450077652281172532489,559878120757253355600389289494289677,4686188167727942221383934892271900849090479577717689304369167453956133160063345132368597548939267600038701661152577537778913484057,2528404746543126057452895190141308630528548189347098,544464754389717305184435056309802647487690507249790473872277520109620288317573953830315231918115062435863169374983827029597471,4414224618741780046776278278303536097194207821888029849563456162862537939154807787288662826248805718622368424767563610212073053473,579418088739501699854017578222035416218617404861526843341953325159754494529193916240822111420115008122179554710806937099935022,4601143073355558255924246935057416068400,570896480361783624690214555511233843,6100823422164700608531797740872492078636985996596164740770734958148516197801268,37212167762996407835445112244949167908134199,36348613619248818948144110744542520,8151539913789796376506342715,36348544258338844324355649970380093,4823762012526714858798968849935998411788701091078061350534681784510937814941527392254284045900418131891148132441306081148725730627,36659106227053290141244281139127319244411802775717392442755366416927423505146465092410114061535471047629230809467720555941412632370504,334986226591504511008185324701949402442,1484768754816504719983741172768680247706303097623518540,69909257002873137182631265869134,29856964829951874786206165306416464,69909253371225737901083247812005,29856974723800339790471363049069996,11403541427692081851591365826777847415650368293310961368395690045589228772303926900823935519002771494378975896929056031763713249033428427,11830765879168023569343670724236686238907984192257063730020449139448592808311121746342835640933856796974975200149572912454352196174384960280494798023103192534,93418447403902039467395726546282562480510943358416840100621490642027350649178531110589142043667062409570057541234529956622643456724103699931,29103980805308404925164449706900469303980066631682456727804818269357125584019022018352274221769847233897880361574111977758676635709204925137512150312391798200102313974270999170732105215]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 847220318790212544660961176993526942553269736508495713849152931853178580710007123738570693540281716990585391754271084762711087575348220832031981055290555264277554698229653023424883841243318037725748139409876547765260276388514401575257884983714695818688868274200547176068695072525030459086809237058332650240128965008612309614548474859244997649872528339691199110910045048380238417623861893865805010626508160013614933352853956062136870864724428827487955082841769945563715211284708666003513355809821029206963667931559964636946269267884323179342340354139290195206772386051754845068647833904156026044446394051656332166478318010872771351022816517101706322441791536841895324303531651659519278544388403209567142529386408329085917363195541063693723880551908775203748915442685420586560100315438951641356154709957007258602193107582070569337162778487059642343329094809730214632406948122569641370887447051258785847125302322256943676655479457510593696346387563298176254186913568411602166434197510624325727810203632907723252754654001117792605998963409609403633923314666473991656607812567340960623750746215345935508469066414303905274908603745213247129998388497076045396629866351817250496248408255512729103991465956697426765130566721593562742064138105243928574874191566408743950272002371814560752597201516932902168082878489619105318916051003056874852440905416316017956306238487075980535874624346919950363850845739037794141624507888439082822463612605265835065600493989512784189872284171669020554651830308084424068767343168847267371911874693490110097151505929049129713274761904157152342804961170755920669244059455650377563207651012660653157754895245173421620423963235828956214343009386739735252560893934576566030453565808008415755681222588601545680989641301126974936270228007218983264076137767324675093426358007235458271803223455269228226736735197922966118997712581307452797750953511909945706022996523078782570094465756965872354771580404288032920296025276428682611050770866659673756457512058772305382719754373990220256386789540994774876215670697349965763842554095182001707300347762130910836295893755718619011712790854861746898193868659818142299366153768068371810622344976292836314692835331731573158528530833406839333071882808132748624463696153680627402167564511307808926850072953728717810625682036609605348826330057070815268361457956053593546328373027621793171133576187425914806791751415227761815110867430305966132980598530404598069886954388324530378245134824234865180751750479374725926236977599824395982476141001670036952053696565860683522975293004892760357747804047850278835132240801740325295288735148812750223458843783180957204366083012925680191647192909946481582079361471767300220796547941883943972411116014658575750946265022912965901553397692374624524880128472973022529923676969277154900698634913562856147208695494688718214901805939137782538623812093444841040896162551988550230950726988474171085716014235381581474961074971261237258093256)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [297767842471780715394705291442469248631,11419337386788289903666587921644752634421616256,297767842154857184857697456816582467201,21726826342336205922723406171999488951261139570638454188714946171996146313408941781400564529642968124327855934405674377296274762671334954111180611,4671454717317423110557282475375389269147848886053461698715322523230396874350748418391527664031619166389865516816907298342160146244,6274845777780028259575637616738470841633713072285715232301378725851946231851651030213890287729834104970163581966933955691107721979095763105761889577224273764165,38389494454014389349962450964505463254235151906620057312325022686142599885270408901730169515327976070523184496607589570628400953007942,39139175329457977939168894828560507555741254689659699194742230812691011251680028949553387141518354156566037916670320912866639794511687,38644596311984993306193232911717237168332378940428120967415951947087937709385251882637482160539592678150984902417665426210720260923208,202828481168863682521862380663475111947267916172499672501364235644015560787849156552802461351745794563151361044892206932641018041949686439753,206177754010417839073513664770223036841569495562546834123141342481839946627475694183489549713434817073255354744453881480558745486254342774602,1661572035295557980846387144087905461615437063949182897844959897945057441626005144580050730848147123506554172175193770940955500680768167627300683,1670717783001561864336762917222065128526809910070271680513492584350209897892078676670246940134465947640811477637463516906469508422016082525658957,1682912113276233708990597281400944684408640371565056724071536166223746506246843386123841885849557713153154551587156511527154852077013302390136654,1692057860982237592480973054535104351320013217686145506740068852628898962512916918214038095135876537287411857049426257492668859818261217288494927,201339915461506279610017365504920478660911658665812045113907743716093611525792917605830422079884006780882919400642573800233139177814283624272,205433471156739137617591157190945720198391366809203020429413096517878971996447574710003530077503923182121133922329064914354806054186641366865,4823762012526696385651362786193427689768322429696146233071694738486360233929365983810468209898643524188443686066100824441503194962,39017177862751398093149882454720233045781858698386062079872271983946332701100893893218498225974916675317831685125550599687028498079571,313496019307292214295579342656091975547329446938967937134025632894712406724534889234360529453701102946786915968928777605693131105348198228,4671454717317447738163915749602624882812252299562748001320759712305756587561525671570187248254265763741365442958809575431048634200,771894385232551241737782783007189104466527421467343167124734544650726121305,4414224618741761573628672219040728332697039190196221072047793268207376260199480007825613474441680258676365859940416004124148080474,319665597566037973105169615542925781645978617804656280296810968259033996347037241965649546984149323655962616717698282046694812820609015643,7282942659154392960007409552783042540204054244048883261281,4594201648685260649,3499679157827115806603095706462625438449896078004707949084692969818797519268048433312735090,13511702159158866962650938808069380506980220857109809832889334293336783527396199192628359666481707881164172012816234078975064379738624871441063059315,718440234277008411390850262425317183250192799346499458,25022612248919553863661164945855692479346253730,3675326569494650787,89103281982357760738529805359459007383235196588010516800577274204233637,48984890803959140869465575311482340699664084972877496279337299190561414482311094186,1390408047244810152659356473456445623739083558674693872779632578,420719489829364082558246298307496883252959183979144291990996911223132224745097369072291324231621481843741203664279270284417279437184258950596435362170642380,93417811292459227365344064644688557482091603908168713326196129805244402883662278811683671486254436905031682327715651185992717102762057375724,6172336408782295008762948897611044662330018002081471093286531981270772516022030382752424832021272154662409299776487476461709416500074562884520831539850901814304282091519]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 17966321109165985253925389139745173853126224116359193904312105110671782322714852177436739008420208151032739157003670919408094478334082357540729340749985298876417406829884915324424536214426542228087756621430729099653023336928961056094944897132298662748084736342455296752628248388489403054645821351363570009207319521756694356632879164025518031908889599778874358935725816780673571958525676866577657723170233337609065537492203758480105509293454633473599880268668706015826342849879922892934718768237341337344950288274459030657155136012218347938408110061046590797201979202327119309935313248530713569588902791950219391379157756235447004636981192322064595947821206013226997763025582857662169260952773130101100175860777052848925864966349310309815562638276025525930705435385491558651684767918656574318368811260347182026873364395869429539372252919231530951481518178487936290102396490347581736001109235229676737768128358765167629521805243785485020771222598607344440822418576695302319395538068355385838855974191325949579956508927155241036555379986958563999310896782464893652567131328307078008796936383831911548512247814319732138984864358410058026272413344779534612052495503751802905939817090443795854305908400042446977090206912791036007014810190366926407547718249989231012827922450894166757949404303796146652098407573865528630104133895256920348754586060824203343447357857748403395496893815668502518553479159242146108228887490320256351878490288210147809424831529374681348904633631064232882745217086479377872445446207706156091007058418073084794214204445713536464415436193841560153160319419690627924041199878016893759532830653749591302074641533417021446001032110728795328559450934599771597722774339853430036229973746446267021377167747947697046358883882860581769750464930278817635375856145533584360884313646839457604994963361445802264072831161035051433260838618017652006726045756172774357976410030612850922723768738941354692091926872778082042996880418631081158078321674286564899687419005690203323909696688771428854416586374608780792857393302865888111352736094042252989747830212168323164685286296526813688866773835342991248901650722021913702120049248669524287142583505854171139989389992342868742039013981397962771437119166409056063474374525612726041652045885990229725535446962496626968627572811988282038078071047325020627883777482543624053426330960953134798252719373618895469245012049888096317248814525922639300063036226962481481083091963952965974482908871909255916630365650423866746718511935749189238981944136557593536080292488618111441394105883869279118259379269836876312442258532932530373620156580565357319656697847437931821001546906225366569447987058662231199654585230403199399165949814626068411291244059386829709058653988242055342856310614589388519981704301542767998882654475828764687293841444878304296283096528431761757163590762313008469797308198139095428295351249732886757231899978490913139315506315007495707203149495927880)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [570911811031785120832593610996785248,20721706229928632765812130441129858615685614877625589921,169752217435575359617527655661752676624052665006563752452329,1392033864445376790408960075569794324683307572757950779691638301392048254565237135128643617569022218331611895496786370261230834262459,4646336825123111292710585644278409929153,2989183882505584794478062296932557248569840,1392033864445376790408960075569794324683262756474015896327830978746206252432110003578958823396288952609695868790377407503541301518842,1404432735662228405268220181420606938484338528290212326904472063]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 9380339586154062165086009114819234141857190681737403284257725058142813459010591605683660342887626865256264010658306774359425569728777146272506016492044761382699657549262888576244780784383697839361249239305523829705731985175197499944433711287858323151861415902278507033079090339907079114262865986205974502354069876217045994308352791871400796940998297112332696705968067820430716290541728995673223250862130866233810631414175075872289323355715539391010775532360861534536733511118515611120367731130441349619529627922936473593341520185156348289408081143334911412016735920412754184967407235702014804926526403247746173090395595193107477899112585389411330601660351912712924667212870416833527511192714620251203853492088087487270367053743009397722318170740190682544511908086441698154918131200912273713983377887991290096499192305989213507849275176858915709003237409743673031062653560602777746154056524291698709982595024382787068616627859850929544902029341478439443876659900628639644955249250436846510931896492105947084769820684032682957668485186764400863947701257523243253861419574960612103023894058538192804443699542130350435538223142563610553740933598699502014531991839076126632870302246435337115101822738856016145018235837586236751068478728328440931496645517062133617995974299796623431322940441240863124208941752213177327187764699566962408676393742004923274463922496667054521536331014073955220756976737784100876456713846940490189129089083857778270075768892436536028756208154120501738614888972808502421135809435040060143972965742464209695378809790181292573597616787169573355138332814951326639203521495935454976391767144559039837889654362933603088340490447509549572353812836710430858275019642539481028317164299203499095501729293771860078030166589480186895571601988356659656114367759007635528717536832558742462425767081710750884805505667841975339894411405397280944019060494793931843106456580819027123496782891852541866221491277853430432336979502290461685335769261107361033589853115984972484563514362201470803768902380534293816740853506599665431419026234391151458965625886589237456757525176334815775459478118411444608475958061849254612844530882327595538695810202816503788557152346649081004091583934321341083031055558998012353918938507039992281840334426727592205655092679000560300861884919787232824596423115949172937369836008469306898215721210268720551749181044712188636344686988031977745065493336178922167843075103231848113107017898267879253175494489442966210002219353480530498647462266839904037790133956816229796458383131303761538192889155501410625291804711755343144280631153137166573600347664610569194459711173098504558657145624404483391576467489237111597633116125558895452231537138929550463607115548496217248062016858206191591849813685951493927399846234590892459125928445700367385558089207622485267723719097587731136940)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [29856974723800044570451415052886645,20742921001395237302913663616652591488471705680891769160514973194324261240990510945784997276581319041115731788633988705395347,25962742186043669524168924999361173,4446990142873217510803502801559,571981209090611403115808531006666742020547852178178679625001026212917429377785413600288732802668211167644153575525424319013528,575617016918957770410044065200846982739604077934482226331066594586926661229585126002327273460086645234305905241663052789686937,1508733727914708989287895327388616646066744355712606877,111513379753103205889588857683512806515668961586628923477400190415279254005177636655436173669541345216845038703598145359873803074943117675243485026951840,313496024868200792714156996815435853168284677341881173516260234021120005796513474255470465536487671031702690787096892856555335005600064176,536331471165348278983293135086527154,1682912485372222027239509728125521431996839394331455856089064474796705640770560446408643721215463808551735931101578610768854706746333021195051737,6369132329543524388225936695675993755578507447204051117164871400062503179957726841740105146380889083244120151697118298562493618785041309483923514110,1038482426398829167846143,536106215561946001923035926271992577,362235157135993127840170233060392805122,4437010450491282843585693623043,196734100451948944288822892711371907844,291119349317379750798204060474693231365,36348613582981044359705234965570310,170158060416100402489559379460521075463,128285918017289500638190696432440451848,38944762012251705233224636356895498,1393962083348150193603015755314243567002379,93546141218987520819191039232415142353119843459852,4580747261503900357601042662088161945467340443519694328913610689096964235498333743338287480473243670810804553894680117256732648206,126764632968600560399,69017936546041208619382311559952,27423036036832064224478404014088978,26773998929514030035176186486006547,2923826401698247856597215777316086262899479,29856964820279730287415812930642712,1017796328190263517450811250754072688138334700111504154,165362955627686440689969849265161775354627511025486430053150,4331965722258202630602662773142931481375,176312422495169856369604751423770619223092367378308739904426455935318989627812452729926280591816200105806241464788983608249909324969552187442354823969,4912451969686253803995791794980,8533844848983805534306935590,323717199973947152854136582020689285218800165849421729137156181110998441751542291278932124270460758840616256770370069774103149629826769754,39143768241303865544883666577635174685219483492659141014703641838672000473896318758115215488175553489755393100250416964684551714612064,201066372597242119034910036312295216436430635813955951860950979606170230075810679455042324043659496669574472238373488590627906490,4823762012607420017990733841982548955673820248054315926495412635648562906906773691872753207535247402747716160902588256929871668159,40891873363220322565889516012086208,4823762012526696385651362786193427689768322429696175879465373631323032390026517844385302782200199286297630648346735354371744310213,205433652999538821684510464859072403701966581394313351552843737541395493596827686010384911241829214142806972741454400936077607225975598326726,40242836246231619959664590447879112,323717188881915690887317236557334346945939956804735511178800195977214433162441652837942101969776637506806919501477726768829573165238821839,308777484752366908594428822798686477779825959888,11403613522518507673129373258492246579864305321223701616231290272488091690974812343724349360203976945867076330524886897850052577207624659,4331966939410756416362270932292633469913,316585083893671599324908543623537130123439113259302466141689682594817591157707365836064559830004976960280247640800314234010190580291838940,93418401982032525337311021281509702113327356327425643059175520334582312564118112297574879246754012414993992236188546949859101513908272341984,323717205519965445807741220367731343092419493647286320035732278589676085784255336413614688295454748323754437930088093479482543229980746722,39516259085523408766175154158186147086503022336004403773031972571658189501932071080278057274133999176049535864026798777381063785292772,319628721047598008170859982337272523014007410351941041911829005904357910249048496456109182065153382464684025881162640132393126117180023781,36722161153980922201277072979485267897459686,300827944157460410707035165669212343557439988712,21038361724870503410903033823716170115918327459771643852138065093398425069915794678904239120727521795157140752081513481262744028706654010350871531,126767874299082417137,4333296491816156267204589899934207157235,6297455139688058971554462319437486204902552526030047692134527186395555139271645025003952788281740100350136537034801406253029448206637481186670931056583288127233405854715,112698325205684418560869563149152542222380705874333795807044607]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 81462163025082715410398256043793406560694300149195804503868804558962498630937868651643743049124510975366384473720238536559006014736791573882725573531196328768872618082924609528991116901119651009865096880150510182227990719062301901495229043064372207864415419935437552346385939906608650161753594780455946521732799990999101875082555574602222416940001536918164843411655550288164166014416036837586558386563474747316003344391653311470928778947124481172133995018935749853075348883743825199631733285595250058085808307467138028615552378414819748221553515369024982950239743869800990350520845790132740582547990173462130917715044336717920478329223206895288983610250256236459715380211572870491303494193271337806352750246777583976469924414010257433626320077536903398123102653152522032919987696490086357535693377228209940855729684594310909038204446428343205103994778781787618368776971068353704966007857084107003670660421701019693204492670037680528162879951783276214179092750334246487911242379665367588221279999401748162346641099028867212990480755951916635575263874779374564629767121084058990082606869137289606944705454904416891200659894864457094305094674050201262598929152045222539440419035567051974762069438624412725271290342228602555866388265691213934232330480610994491846871588383189896190662672145608386492546780663941435649442115452090695814747111260114477225507009217586693827218916204197095994935411430665637868865788540970334531980690298358567591066114741120395300404717411008612550326427500180188293469495212089213755537859136629556496004699875007878117220636570480699482712779418880315199185979280679906389767274623154203204838462966691475427703619226675640053737000746896769814978994701062262903515706232541688516462163702164690942828472151900552631340640854695841931980974234417712761665216458534359676733865134351401789296935189421804128440330485617511678661191081972365847288519899799077384199491055594916027934284337978737812046269511920004884297015364374116633007926016696040024722797657412124643805151178311629858862544674378220575890799669670348999857360771193292376086812651942521757259869750531632032389183632761708327142982671799153751110124630284805810929934696373652494990278193167782726750506118167451107538387846391551121753486669930702524427716941191265432951761384294349431991902871346672269572271844734442213090958099383330526149580051804591771238256739790341845426960959321348758192302552049001500449745406802997633216101841665781141925333514601048322344420955052417120239192937355059931334708479293889831555721676423542829285049499969279304433662997114462325892388034793724990548056343567560901072252780689587764289733934325371072911895935316218034581821979745440712672116593888361562620148594882763705658448728310154622112360343935166564939659905481916362347276443951651644183781874792325819997950363062561377955396029158040839980589255827976028314401856682304795997791079632274734774657953321601858039433296141745324116813823373126472145108095584942718606990353743447421092240)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [300276640008487041893753164129559473362254820046572098248601621335191609328410765414745172215773933225091261033053562695048636779401946117,1655301149071541764606493035640075980241341581257778184,39027224729773675872052289501278023436632653297292403121590129173042968662527200537888979898121694704778673980447617567318800238486561,169926091707460606776231281266156615780008263785715088171509832639876497642090126643859553425000545861764388728475942780231853149,6319184352738105065419416626512925717530613485788951484124825055491825582854944979262882450230059332543206735725461577090511718712838104757680841884,4777731363459225822652452982002015082487946129108849989406858051164978824631815193654776633849563513161962458455187307803059528862,18198584218169183142734735160084068480653730982,6394106309758213941599873786935972121350797862379805351834968593132414415865739021319194284794823317489196929214181472611874367800445349959322150067,297767842768925011777589798858937836740,69691375927707477293315879183561,1392044698161444118954279361808383785689049311245068311417115695162990666246312380703500535191730678388619480912095220976497947944141,3000198536369909055522625427315263486354531243430104006440001222589617064634198350166022853333051301999460269792986324219797126096081,4824311515542867529519044408435846144850865851592636597310769469511550966504529352055022970730778250658254335562328005844758799570,177966327315993369410035935498297006084196956706928188014762852051959997289565523973878432657181353849193379813057709167960641009085576919716924073172,323717222155305862900628177265968522339022489543462079312591798105548273717400974083162969873501365459518782403722101287626705659274306777,3111105322812397684991385816794763975873804493394225644470703726485123547675670687618353682017066554780496191405628181520525813720285,4824302178127308367257584212632120181959928275376489726838547073847317715522728139157263189933180789679855863336458152389822751974,2382254761330342204701780135732586274892537961489640,39516258406618696791255963944496559634915857544629130237595486541839922029400851551889959792504069430699445951048658188931046672803067,11403541417536361403040466753949015164923092798864238937332652330485614160316681420504997120348710254867247593770137747184355446710445310,1393966071032206892333433952576040139662598,11010178381725551038460144660317675635588444486701069477127,35981706056431666090245323666753498179020040,4823762012526696385651362786193427689768322429696146233071694536286760230299567523807855057251413471909860517011807216164426327308,323717222155306524097842079567772924555851020027682937956796216267196880695372708863588018585091610780849250578829279931483682098242495759,323717188876499659274468927625585550332657052766748548000696250109448683070599864509737406325703750364410244056317275321437155451541234963,323717222155304706032508967158366383130546563662868849336195784106936216888019717650054496781639599545356408579472541194912668337360184599,297767842471780714951893359481869804825,2651891302186575076181086879913486624512410958638450577901885980618094662266019181176679271784642187652922396079509287558931288203407105566049,37641933693393025959726598351746869549731383286126559895661168168478381028028909953543601397548989844248365748304026333555448384431458,4595499056217553399028769797014674047485740438970014751387640233867829159773770242379695035240161329612209106059485627044029637987,1392042666323060026081629245699526152951812319865345491874817083399587869051717222180709956560570596105189380943651656959950233642340,24759336080183554944900108803239655748929014866635281595860155160448120514128548882553602282494600981405201163814228126764144010251576677,37525481566239951745474806505111479837256812953996679050773942843789811731098713590233438270566342641543763279904229278343325995345254,25122755442331358390174770707183658016105835546978940626000900260038440158185247844216697807851482764185582424617361215730911311065884007,38640094783359383319061845227248900700065346696392343934503707654270142848020592811665218641683147694362447715716169720197604838581608,1673765248691580825870131673735694833459254781604018663477818632480581526924499828661143987731310699935095163326522566490306122546751178602030441,1685959578966252670523966037914574389341085243098803707035862214354118135279264538114738933446402465447438237276215561110991466201748398466508138,1707299656946928398668176175227613612134288550714677533262438482632807199900102779658530088447813055094038616688178301697190817597993533229344107,4626639419739355639779597671430173792858937098370413146784482184666820593381539160947482223376344997535524585284348402383668225388,169926009045179137525251217540251836678554763488574059493937444744816739303980989427300824099458946889302003876605933590243550573,4716808445224209114040808755056137238312799488051561407213440896851943020086666520384561829604113750004188980833422377997587031406,4580747261503900356699055488315652531190763613763549028363149084763164270948439692100982300466407097755328426012016229278048953711,24577626399109653222262777851267654615340604526463452080789782610652960692100199401722054519816160090015010533412661582280760359844423024,24941045761257456667537439755211656882517425206807111110930527710243280336156898363385150045173041872795391794215794671247527660658730353,1392034543267517290710886656132354996469827696932578002301913506371271812455987809522526167137954108566257294971287481903606745113970,3022379892600531609484876562902185297363838506982199514065248379905455665825890667681074501021734088281379672654863267221998640670067,39516258406618696798645042872040956756335814733433172324953952761511133836502988105903409620642314225099279251980933772484333436773748,308397479019809179343109742344538428391414637486145485925218854964380916329453871026732101969175875373061452233249323571435887393155163510,308397479019809179343108511031844791063939253766142356437287446222528714284245497642563219290370516085229845537428858417822112186030466423,2543518739845694719291680485562897350976297859702449817359468234869419364041344117189886943191119827127331575343389298110376677757045321082232,308362720816275668601558812179958529934961556234272985170546665328378693514944461270450673981697080273234592800570060441093060255994193274,169927331187402088492354316107359177225707942044495646198795991356367637152948694727632975654770120327923477961998489699028673915,323717188881915029770798644148199640536061513125022839163539641857828526001487796751545268870703700376332391669788742530346146802769700222,23238612482852622938003934053403255117115991424,2651900160533536907689201960716221865053281014368306355143269212961198507864206934303025498714790993476954519527684571668023766287765351802244,2967432401262328458466435182585465026749830,39516258406618696804801606340227594133254414749080611900476412364973865032105512874718624096075388199042202206913935148111834915120528,36348613619257083251618719209006481,323718680579563813369271596893863617625497800906820974469598620470721253230616193285940636391698818963959101654065852581544862697981584893,791362451657271152571276819758788038272278269231958869849472380560842967732129362419294601624862964163150148764582810375106655457131942549102165597011604319953331711]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2646312449233235742541486118327961412710420888582140822319053042080146188038667305018173165095803189843882508472395908374346535975535109426031584300182010218065162883591838583701107228229363716335254681777578128187193651759539727419793927909704379904242284013641159369153226032808752249742631003471472688279840219256180064429665175664970800771365110335745527800701072232660995456396301265547501053306839593118279687276837119010112872475779658477645686272785744432769400475635737050291017910112229051266172355481354018477235915018149532333788137255395683804042346349054587059501339047154014705691725684387504762299940090255040350177666416723053731396802746947477543069786592164772161823544348797954873431528861078905576462016388128712714787736392884474044945377475095438048315558061801742795408603953857960065789249081209423093532916068661543883342816286546171738749947912158734673452377303790292606868930126360601419181464142165698216656213330590644137090907788650650892897639863635824358741121512631960048101824500935793655403805659688621544741609439122296492071871032433282860193924335101225689564432948380325811414343367660825573022263404409070007894685158919321739896985857022586961046623898293835928426170099416329493368748771713235249818587825010094771532640471015459144847467351458626025692962047730091696952644837572547330287509085641838225232944069038032621575314566161571725605400232715958935925453432256386838194617193630147686390207837331175972676886166207271917017390428161422755163411846241199455560320319888145560902012411661820614412391988442172553794158639305516477552303021720261582723853047910374303784988429495808651533751906061815675173528081977207422045415374247234540834467264245230889543873425587352905512880906669751801880926712053473369312620073460011784597985795086227400858327755273567030662885293077242927519989037407170284055078836254922253574629610854055486562975797192994631037901490963203183305914423113142765902553546970323360105855776733158497463422009297639512010959354582632898290873123148341360292563052280578335510167971162698330375426144824130452548165905364704599609512514651113137793939328383201195460682592333046956598527693903596818816825613728215448448025788859914963638515577030871874311134712009076831160157434530037484247539439097429808543314568375241381054690278980617696033168030745261913056722944980721724370789747972158535093736467382718747891921742113473035075891222173044961188584353456882427654580771386310623536390175674814637563001471431554487798724522081960632838543869651759028253978108594109922931569556262793894661361410355591931317919938202848468117750131469813302969408466328559173670902501061114119636217202146169891182955413022917579052344065893878748037063018751255499068565425266624047293924724662695651734933550006225147228252506022432207229914063719691904877754777428253667850470699071574521927722315132926525908733270795444351875606242813595815752606205774512419788528817203138539518924874557024333953773577824008189725762423644670646965293420153)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [40242836246231619887554211526125105,4823762012526696385651362786193427689768322429696146233071694401485381389989047344430624652970702753219155668443311230783026472574,36348613544294089912403003083105919,196734181878692968323995854476166866560,3675361754941400723,11010205320123730321662732990636512262117062784849701611193,4823762012526696385651362786193427689768322429696220343627640760742075041284761180541918437874310892274221800058994393013526046659,21724366115090734347791677845072495635445314136378416609142347993950735171255411389016660929292565153542461230647704091310401734108338416393496519,4823762012526696387304883586453563736969533050424879382382374556271222553475794685935467125294924746873720324377597089113329215433,51428001000315908326980150339729829528811270241782253816883150,11944444393510303110688373555256787850301296972611604288922093358870177526626434690185691542129349782793371265344124700973297828676055418054698188862654621695]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 25070242333995092528127418388212060994207316454605693053634014446362047721473631065212424146061215400221340917278689906477166919009307637225575255464168036874717095485564068155254371050422934333518228652082397475856729206166038634256735643000066400230204453000211748077519193049384133621934864907883081798249884100215822591244017569339730072084188516083561681825315076874895270996354551857738458286186455669677622681656367722192109665181502694958906824269716243064949461620087879844591767542868667336511339934065232974745255438722018486336691260673356379964948731087452529739554998180163018569714731984701440063790051577712015140192547488363366778045266566530904255938601646176236015066553294712001109518038928446396345151837325670762606646163958327704048466381244130848061024424882942525908315537007183703612591454834914695976448809185915774557958573007000486711847210016847574877906857173422399223041609028152727279706055077147282816424219225432068856443540406003933599432049754404154795973180317467782094376903399439987680372096197664522719059737483081512858201596989260901201976610243525522873618370073186106642325971185005796952447039705495216654529464748224781789383542718498033512264742012300085680427626158185772845185544685546596080890754468347513997882534698747125373827248801396965547713667496940669107933863574568554491661730638569883347661236783271828342907397087670092972685466815260558829259037115967511917074973845593020495707944397474009733276590365695577028970051525969776319285502989841998500466126942499526502629898241826837804102055159933585559256201888747177567615700147537005509329111737525257654944301374198082605346149784145421548031329259009164824673654771849576154869194283247212953669978136204908614361498586284484247743424369040100442072438732065581555326833836437212691175688791278401379973000602338736468264867404485580084933883629140274608309391816575303747227499530163981721948874955527570637172448845117689442717051634689439975961119615462372606250042976946455966757973594862297114014958564628628169424575782986287704640547258391565852065054652428066122114950434864356677157807685718151947589145552097585296621788429617893567000464895894746632005255169813548198971186504890422859288107574932253294570201170047345231383743077276084899723347516878905516532201193067995495012068172904684129402258395067542125201895203182121432820588969693162994304871099571984761601721195258217295748871559363780362429335012837250685061979721027553510195595919522200582238477745923449280312179572349664453375352675438249855680516726840739744624732272603777673288568828380912433230832521223818466714497786932373116107602497452559003758728088945830355420637408842146508347303408513405900782755002760499078423971932080440153090438096311976680917421969019659407537477578573074227644419088032563937590625046970097269135287256136)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [588838136294762742389082371361502403536172171593767850716759570492414777054311352918831057668880950931257729482163519955773711,2510022013817169527937209096807706281538963158634020587783609297594905714059861090301197838602012960444605593494748095216094962976399365875987,313496019321508057872448778099774576771713431490357428940831185931850786012393138454770707220041400235634168709700624403155816467367307549,38268557044347194127878337726573727483804864128291984513430863390467783592774638978177862071265192990897397293447341641572522301434151,313496035959558473909391354319306279328071412012620909812942302318998183693984153903449049216540905802836338411965477538363516865847863600,2568159662857417130461372093940390073464783595389718993967670536702173545994403952758888222789781756478552692745586770448290982251811605424434,4671454717478842049482428448438545982222449930172148839598142787993297917497822795982655900782113418408835452884394849300719446324,7563002277605239155695481246448239157728327200477345366231433614895420,40242836246231324685605844165339453,38268557045999834049853959223953515753886791727862996346826073405970925800136125090682225303026220348479220131215845859369751209421123,21038456249201817301197158428922214052347756345598202987035777428547737285742876340275543006831474884347283880645683444090456362214098730957777237,362233777308130038105880238570134939991,313532152754315186931800699696200067203242196194402867554285126032889551141349185804691257067344268875726696502232713227568125247257422170,3066742607706464647238131189848474636618821500188212579267976053195289606750780677649714091519400321530937932030245724371262227196252,40891873370475058345429379814435166,319628721052337201043113373324233672846707850032850853634585308500561968043470120874206202642292392062977649722645627480302021700783024480,334986145461851587815856669872042453346,36348613544294089912403001204058467,36348613544294089948449396315564388,294727530658701816853314156280345896836409698662,297767842154857184562459473043316910440,290802512384164065991721669342482283170977917289,37641933693393025952338722189936343439355297694221552182670938156866968400028098011861531286807423169362142441929664641701433187608940,39516260439448906958952785689420329967336363970616005863726899089357731723576054713712348002746304393786339683670787115844140533918061,583219160560045629297991091243223849697630731788571460352840055732582327828802706479316949380143371010053204179950821410187631,765283548991255468918995564409393020782578804256611249343787741206950301933536009085699469510157257891685953310090332845571162999083442695678326,169927744347357952686654426352965725499444608453168080491855529988888623953643699065093472970702507625676344015676989573114734972,24665936467936823974012618985051144245982177661,38803245693227757678422256947869334532696447,4437086614293694133112160037248,11403541417535369738377194383168266510598775275867511134878120494730919688040739806324633700398646072110201189123430098001459062264408454,373681307167751833193234177224299058768654749106906806630104352006845302453836240937471276615227226475772115597582298546845100459,202836976229557603422767850538535176326040396614955711196956087308131530822754051134418928504251681950763639862894114206765388814793255791025,11403541417536361403038002625457784837355518705132596616635075054308756503270498785268197574787587266159584430304676003062405190222195183,280146264777541829121446888262979915647782414438871306811088276958052827877918252548184933931749357017758611630119323473323579996101119743479772790728562095845650227391182583998975]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 37313467466831455966114477539939033755941059711619492184634984249746584102045142725818628910082131350045700781101738599207161298889857693836179059327501430147134186454036084872416806113746096106310316818064504644972424720840694146849199923899464464163595083953020464751761580372496779283434379261664101377948273213337183722507212445958152890746623998621340565713619543199763355476961307016268335363499517607800278893851080467829448353673790499670557952986745065354732552145174364065677192360329366552224877819084283122639771753479373508183065014090409184753697836678019794081969215034628124878974482421484047174061015867909769093505720058587836212577039188327810119515495929215612299935337500802141606036402913938696093525631243392626335059209062740130041289597588068290667489869482662892168228344740593780524202640571719612521099408167737473732985901068113464123146528843179632569931893941782874271596644134764739711609782815644376833115218610948308079735133107462133788775267531060331269115615837950542817618562674663266408378523135621778364240744728872236073202783682593369124721167055474192552553987662715758620882444315082737552165180857157418206729614552331647913182031720904315848376265085740873912984675009158287016777355961640697010274725234186992904531593710000091035832805829263641417088034446851508150805147135621011036806765359572192656055276573854190179152891053572975166226425558486480538262005409637583363059241748751422081660225540567993750195255708103059134349688679556845796159836918244172825389357084659038664617986071043839083026089829359250143853082783882167632357185689238736170283276072889550375375006157883608016368248244421199551844498611185629132598184558444683324122282708304038864123513787627297988653686202183902032428903391930123400451520624862573670219731614557570285515305284056855022810808173974259813971050571722139832299779377650279454080718926812071293656383777053457824167886267758083991657236193048716102881381073618524694535985855936801871188237474727022406687548977987529837854263723993851918112088701019392857994621589623989982190409860704901763117796646760862760362972842167065765331466833202477472341457685476292237318189477586961263773656239656327976369013468388886632571554030885333852107904155126687119755113327771370287552769970878763648136959817506769938653389476820905634894071026234439370279728632207116535498475611563330378684280139095368951171705974103408201500856579375183502994509252015113358070630508966367031791197134689111309896143972228712248940560246124479349929679174288278438599451630696300188156603744543715573955179354919416367299841650569613014288259194518798948904000787285028526667019984332643163070876413767957152149893663633687942147689556486181375581972303556508660901750039709609057468763757793627815446185403378358785508231982833512218062669444882615866316396689191392605963014451394881427803916771927551284068)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [69691372300930018442830211557952,39394260941812884882842795382715607737481985180465577876345288115700462051105209093636454911904501017186760962866175709532314717497921,11403657885233613606167125460953763312914048665906468700369452185902545348133860321910952281317053264153698284735446313452412886992398914,8589247504806682855256205891,11449101955737502082500259047168316748505509884030552152960026289438342692801860273299988737601542294221265729298684423718200907556563525,69691377136633296910143003404870,69691375925493147428529279969863,38313243082525698025324901408893797280098888,38313243082525698008399644209923057177963081,38313243082525767351176026633343068502338122,38313243082525767351176027209803820805761611,1392033864445296095100269639498260149973280171759165095559235747027887488437893276489786744425608358761561302800983818214979265473100,11539962343646340625517695657625290771529645652410689594498865947935606390449128948358779575731649975516045142307326675856049853712935501,11676239052341430263361927486382088446927516531569467194994662177244740555776171450616472358083875037357763769895152924721531873080224334,38313243082525767351178093281168873294506575,1408686809526929336129429611323604666472631172038937782059879941652348528820413776596326259463057443860787820655204064495017316690512,20742921001393132861953189391294047728658870712775991895189775577977769093725332474725792599041146240878182861895312081005345,570911791224741243513593725497486115,2618770760625307348355998705427356976446968623181775385191186585431767734136101651132405177452364042393520082553945341848803872038566360099624,319628721042859228226559751376595645562272226085842961402686612508547065587572069434218708248061112216236978848133239237968611598200318763,1392039281716499812619723684348751903410371010564271109498597697938082573756947011537876419483620135810097477357886252223286464326446,25122766549258973712619881290523307307286274970263325228744930245004233440181656207099366268393484305243639045642174186605421979152526130,2543518739845694719291680485562897350976297859702449817359468234869419364041334243158084135655842421467966902690703988498897529327715755338547,32453598578868994207128212440460088,113146753037957345433979034867689394694020888002710736500333507290086521754930237997712915975216288071371678153658519662317246751401305975851774059326269,4594962609056765863322597923574573327322883699627640662501064093660412585907812760340850971647204367914490419421441022559663532862,2492242539173290361828934831420001110840483811696562021700722440147751071759109516881471306606920837225953409859279291911420285930819951897468,51588732945946514355053174842030959777808434455854878468598880749929462427019711363571187406640838550939438870263741576560678889394655521813101866792828071713813671905962923,20416450880907594644103377847141216856149391456734166438798653915321453205495640611527600845924699391865211502652348657130969568412780489594743785,1392044697086996142336246335137173455900906588795522540577594918293822317492828780857195783463382381750788182849581565803297822059507,28234020732909671341388541195660341135461237217739744697275489062162043598346667430884064426986625876724348548869574245306024863194620103450551275531079595197574143]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 9221149902491454374160467905587772094394913279701284998539467097240884569005978345826942173660246495486151204834068763475064123251198307949908348525785452754454945508268769678731639516705526401178412732257765792935972990313073085679433453336130044579889236921283492007609025796623123802541321049950301173872688009096894357096933811482084090004989308493884770796346010223096285918115896970616830978635134894629894854659210687611538155728606953412067752977204390121724516123676727161011244125940909225369885630753435448438472464229619124863055214205242326065905449086521205204567311248696270434632204133929018481708880934955172151077295867667451250838160570117704405102405306376533363941333648363448577181451436160818377443422938270465689662611178675794396256434019423233142677404903128500379137627906809275128916482584379659606496514396069085122663502331706801517617235036667715293407787291994614582470549441196667248297082164206216762264875760783453511180570513772215700467032443460003047929252012616382239203090673741809412091733805218756482370161736704797157799765876261870724191560863790886114687541971665851620627607800481518334853778068238433910485957626753952189375934538640663432966572897088990791564114060928327219457171826617324542737668944703478909324327237591957852174094492006451108290137154554556619388556662139785325435040178544367841826777044043650404009597547524096043576333669485365440444049924036940717344630505746406337531593663307982367106292911684099328540588226749586731713733394345519267536859148985308063762650725168564925649569086122397058375322968395220500764079816744513336012589488315869134013100002400549834467839906344368872539263952119082065094918958729260664018040426772679308177760341702554685245523148535752395778021584387242919194911375357006377785336034216486671735750971837832774678138798071291333600938753737736069646638075257241830326883381101163225651960609988652675424077424790597235993564537334830867505730171092766933626226633072909913381445710221925769858991198950789781668808704395033039743137676989101832168288928300944332076979650688059431625948969526419355822360808627560403606247009074056777919116310714947837812951846578968467074788586801843136296281030324456477786563745821186900989384205845684444452434348372437401118837237847726270043597347906052719253731757371923858577966599754549560455817656972074674784207093519419532152825721696209972963568021032355119630726542789117500922223751636301238761817798541846416787895688429362612973828112854571638601469906276262498586715464255524902016318304980793784155259099819018816927042734169424816578061131210752812351251476754719921585426696671640451344504718778226038747453846178511190036195723607536186959298504814353019199388693705476275443175072454226658265387882721628166453893154926952461204894978286841674672682612999333467494209878280883948458623346076570139608412811430568)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [4437086614293658086717048532003,20743082420334162448886726773365666089515824368032651980779736095367408315368102074021747770833338011051799276184947264695336,4671454717327538345688273648263394468237898453160642640799555472788376470825519224380106612034282635990077376823697397817941273642,271180036964455537027206124799605353519,297767842768925011777589796659914583106,38268559077094540272142499306555942300789967286696888404900183278081152135063523183344359519999441583642513638738155508521102162897988,4671454717398146740792212555011798508097355809099345533572229553217339812605927557794629613449937001118831145652022875176571087941,38645640124400264870756623552996975137554147170114107401049258628934514297997690175415661822256383331100465335906596745138491694885969,38645640123739208901966374954045059829521376130285702658799427720143973445854940059731141655556961971852781262856722521061945960934497,316585083884869721500453616768414772033151435603116591515855850877794314821375140609681373574168437072555916683134369546445594555494542436,39017177862751398093149882454720233045781858698386062027997416005628677151341092609326315507709963545110858995448552964141946419391589,1392042666323261785285670577267660103160365108369322267388631118750264601185089398494591868541401160385358842231403530913249872686185,20742921001394034849111283414039912074406149540333752811049932134550459108013086454764138597058265627228558787058036354690348,39017177861677151883124969650463335639925808848369502102116598007360109262183522711779795732827412459522244758185759564972920848624941,11214092177542864802672232244268047118746713186278837577906144351689490168871883554604344995198822795671218263991217891450969345912455852667514760501,21040777667422374617486722502339382223367945428075083909550491947432329288413067906961262988294649950489155459593893690272966128687070964630007125,4671454717327538345688273648263394468237898453160642640799555472788376470825519224380106612034282635990077376823697397817941273942,93417811292449748896715366760196844641643184480979652324565447153112100913259831842128528854153347018759795430827636975027831721584314395991,93417811292449748896715366760196844641644551846442839280407701103157847610772438280452896667922816219767290701579711073937523096041489018200,765278710107748342961892284499532551304340965900919948600777012937703769933551150962174786683220725545523134065802348016571932553160655269637465,11403541417535369738368575043969341386919500957812755504101150927545639476903865296201076595215458273218646762845843762969184674049535322,4564356874791836985094294804832077211992184251456738204217445250284650721550075423955706827833648952471860295958789782890155715931,39022723202800695691659287882040434521221502612365218455272443851898102795859255260149098341486546313721710540597347630907232180350300,11403541417535369738368575043969341386919500957821708172363129235300967229344980903408662462206297932358514469834086926469666167159106909,36659137365433644018641138564082246249336842474230196877140456613641239034795542878830604591232009166390024127465098079503824944475487,3022379892600531609484876452805291930352238651185427115835078294649092048860084677674332320520281654503533261369582521697273328545120,37897019305252140936658314005786653053517295522097038471846787107592170986344667423720794840984297345008813702173057356968408532495713,20742921001393132861937510904625635497576393528429307985175945706265238732066792033838986806713543300586006322398429146361186,93417811292449748896715366760196844641643184647853637516532863652702955893102181673673615741894604568103243796788676132505430762611303099747,25122755447071956480513276726233572770135585757248774882138001845233561991874177642714024880936797239747523904075144071656012615419800933,25077328022062882959515437367963756542607426622228950469163028114414917682148273572942322154936362111998273240310025993109277422288743784,4565710882679911611787098065361755335274512781348619793224845032179571523211975198669793271633932099304049374658820036983802408297,11403541417535369738368575043969341386919500974118990022361106098767394581047843129484623781715043998067706990769441168121257860205227370,39022723879969903721170196433408678187291336536587326297442981044208388209588905014479444104206301193068082871062255919318768396905835,319674181751411549571973422804531859266442010028898931988528859723982725058103228180140412367493754351235125687961108761637865721816001900,51356984878716308894054986503128438049056040710478459215957214512502040996237914113606649829093286119782007843193005806347393230145041623965529507212653,368942857983463331235946839337341187243947902109649716576494876955736372803656221610639916499627862593340800266276958028091731310,11403541417535369738368575043969341386919400833429399379665959881268220738783674206963197724064915946794069237987995608925479745001467247,319674181751410392703828353476989357908204433594045642625879994873993910847888941701552559062044289711924667053037685580157382115801017712,319674181751412210627916353833190449031988392245678701006958973153825252326065472540452268465251880815297480592572093264083444461073444209,37148398487839520914721640626969400650519697486709664545280822803128978435239508592642485953262452999347030112752896497769890984340850,319674181751412210627942213053130811181750042799938760393211824005202009706898502585931648678839579540445565403245956352849890745174306163,169926008843412544404992089330693205996145814692111993646327057732282423943347834228910868938982652691915127161605481841721191796,310488127422570156163535214771134169564114772135309134659010481465915362455385096286789502862171900976581726681624350300744449295709744501,319674181751412210769161465886395899333508889958859731246480427034254574655241932915086080865496300947417509052394424316728395876683328886,777481973821231004422111413046385956491517020723304344596001529314285610075271635848585067759400626704588998800308946768257762398102589943164279,379773598976122764281175019744150107960496484435336500073254562817512237287271946700639816523472157820283734684094940730548661624,2568159390231886632518237739308050565893594572538899541638292817899983545257790902686372925906033201765710235168445411507711621938759757573497,37397938760310394238538055544509461833186836723917039429133191131998225508588924929516848421081750865071123919861577258565707464027515,1392033864445356616582088226793696835770462815133220091344821988298062755983503794141204883794391292996744489982087918061193795841404,37402181705077668505138148534413923106210800497684569591091744353712513477699502136939640231300467260183063810621555230431107673599357,95279608812305538976190593643270845716633216405896696309458754525938228290510376907965376780115836844362372395831053778790121458389517184383,169926008843412544404992089330693205996145814752850042019642778299761300417465975464337305452953690418137788034539200615393897856,306399171608541202140767669423931361600889897468486409546903195985141722964088504301951234296883184288418705993693462219630107322025618817,374358228479793047758560929540745647602222193272493108324874719886624305045464084155639866511550010206812267475185949379320196482,319674165115393963271031095777802949626411293744538891278223432533071520141264581193960662003583366110251773007572829715849455034962128259,310488127422570156163535214771134169564114772135309134659010481465915362445511064483981967584766241611909073996314738821596019966143999364,37402181705077668505138148534418402869168270743286419476123539281637486853959417431605364153019573329099385651440549565585489781697925,11676239057756800547852914257549447802890636391437266174483879447228119702481971125341625192655868636169142343080196958902563870047579533,2460151019580292636077021962728941063348506116339773827435226131675477941476162416700861999816178719740330493103243906999299024437841166970256,39021679390385424127095897240760696551999734382679232021639137170051526207246816967370918679769755660772230107108416311979460746390929,95651750355598370699769443878688248032993925911781210849157867379680718927287109638745110184592670244911893667085717323532760806060906884500,546034762315594145606945855166380478707282968371830641768078560998397002071760193276650056292909386237376198503543257505574293,553306377972286880195416923554740960145395419884437735180209697746415465775359618080727137607746254370699701835818514446921110,4414224618741786203339746464940913015794223469327686893272717173088579806075652200682689622687963752101470750535632486247696543132,4626622728076143686002474135568645965390181431152168298683695247284739914635310444086000137348781394724582183606244770543871045025,4414224618741761573628672214560965375173829160506114732100468779836981514202327739465003433319090339950375960769568759846373797331,172366123817506286026576592533463040840388010836020984631940071380653404977217506889088361966990116749780612986183327068217464484486877811687307718120,172366056749434149039950234851243883247583963412227686272714401749438881676107427894125500843015119154882528210856519674187068064572956450870958075391]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 7880010931252103341829661246746056795090444858034977447951046622085299259277050980016725508791857309637964326234585059213217028617218946507391411502521969480597651651361282501873179891810655125401042098516688768716571758834862318581693847228515533182041616864011537309217365690399411596414086314379903998354482665155650576570984532562795210315026083559156290691164321476704490359348753697195248921921525873623939489208268067975552824010799705306892070280854576361774891342640058026084120980397841071742961374036185716264200887825978092150543520992462307183766831057827413781349177730520982269457164275639538673903446017841761967804853103652481886404642311122059522759266973445947559379935228020737585359077848561635450442271170285726174002634399628070440807993048247613718681757662840915586059366830560821882335645227650210829411365410596149977832112727819911773462961687142692066027197639331485893548266702368865010785355693901451093452325770846875966398263829241356225252234344696832519761448705957526811140323492750876171168080433566114809176169132427532157875091313735914740375907954912786440939078480601254169352048426126592889261682754195902973242584318586621987088396764174854846230790251556662738047741197509030836330860911895100239912679450348437301345508722305963306978770672899192651961832821447244352789038480329534154973385349779154658133712323395001986704749874904521594847077652690027178633992712261703501084787569409155138275607401726092011303830272392681906461762660599231808942815170348680035607396776605070265762378942774384749604135565374670886667797168802179955429399908135566412223759969726439365213602688463516128564873234544588863025568261965494766480999803824207921250587758545736513615272581994911122676050633638615548445280227979788872258052463976823590944356659474440110430721385359387813004894029677946459359381536795791155587433188558975045984828421561342641329714989016953434760756479036306942324016622206424951843362869945213935371261638815255240834149591308547783254021177783697439861264362442707651359966919611653203157714597211867104040568252052203107603905909630073819645606381669216374211491336284740026235794712663698485503048502498226772663189399488089258708312186161534193081544522040419427437104857871725711444976332529091622805586282984155180082881413065273503828574642915396965860623342500308659677190896112500087971085509919456133133910373248269919217646439361744400896469991333788645539610984333438036416415234931017354473663967571329943327331294797041295731295032383527988029548723888049650269215944871506378066019189518640854765831466380858844783665467468787847402044985948549278163337154242386755663903128664874193922284704634603753249921642510202043390731052431802937874607303090247051581312387966961943068343838858686276387166565769147616440296838290448547909886935700911288574076882887269148431104121704559035392422021031317368122114984679845523492596132447939905468332071232010984389493293046047733163145706405468901961168782629674522267362113390719462227958079280486942832623638699500125715746275030312074352659899227226324455849641685527820887524263204902879885240407768384795790650730073510381356)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2532094848802872663810731311599809020700243334354638958656101737818510567021625043768469704560953265857370873963546259381]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 438 s15 11776 (Replay.Compact.unpack 438 11776 310726669610230899948975117746175374507937205626840576550726103937594503722603376330110101268342605634759184678462475346052654146905248120546468239603906564196558809815701905656002115923206370897661215839424324808961467472617197249356287613807753817975065882901388885391197927821840822829304630102728355545514917014997157703141219184465904680039923756696009539845671380613175936445707106259433295801689933710588850279063055188018081538138081943742666057454267387339231834003848221526484574724004795836475604364422883342713837627024625386107819260506484289839465914180731914917049259212318759427615190030958374438869773775275988245512098446009586025070899841952990313558327085876525386784649675511281152101717745386801880674590280356633028693723107181017715342252120373282764711198550597506322344517552100130927305063800766742770773198365704972260751169093102876084432925225184894952652513559349565710116163312517225837534499373884916924959850386141925128873610393059213333057544986904094311503802377632057176460681655789202471806200342368216580817726546464377910026138302783232684159454732916622029215545869536255331895694173757994335012551379257440966025800132489397895545503638832828744530270680197313437515666965737502994238459462940374131000093466251775411321198786556338558699729056922343659160678596729297465317630292429553527539150719293022699359734552132620705453052517011201828342469789132282990889706730085009218443000276556439566405923625392269872470126934739538256619111322518004065854348224740828837903337841702216439851416592825325181005698403350992949078116156473084682029817750093692263042860190265779246249827227153851543710093197547316866392670061453384399022227774905011454738176950702960697956841601604791855833882406395920149986024409593445733246387602361294166630682894145908515691225829058763764317464628747804678817369357659610242949277618645873655437170273384666830564788323490540524658190137236485310228973225160701544144340238561893375050692057126315161508862572366653798856677570655625016126096961622990875160223839628884070256324654030822923931659770151419802009992561667596835404749425735486246561706043296667290377584281995751087405670821985875438813994271963915882104082499052453347561240710452870030172935793074278326152129830847743535333497051893775878532255324419108954521046782011254088413132405444509120796236623453061293239960201520160998332912615965075710728889241370328140534919426910706460523266853528571129788020055407538219163680885795421349554410010640125361908021542342484532835749)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203496746553605064991016567898682293660512982950628819560 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 12213
  rw [show get s16 12213 = 3618503004345730155203496746553605064991016567898682293660512982950628819560 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203496746553605064991016567898682293660512982950628819560)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b14 : f 14 = true)
    (b15 : f 15 = false)
    (b16 : f 16 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b24 : f 24 = false)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b33 : f 33 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203496746553605064991016567898682293660512982950628819560 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203496746553605064991016567898682293660512982950628819560 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=29 ∨ z.val=30 ∨ z.val=33 ∨ z.val=41 ∨ z.val=45 ∨ z.val=47 ∨ z.val=48 ∨ z.val=53 ∨ z.val=58 ∨ z.val=66 ∨ z.val=96 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=134 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=173 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b14,b15,b16,b20,b22,b23,b24,b26,b29,b33,b48,b49,b51,b61,b65,b67,b76,b77,b78,b86,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
    exact eq.mpr (j14.mpr trivial)
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b16 : plus l z d 16 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j17.mpr trivial)
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j16.mp (eq.mp a))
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
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j5.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b14 b15 b16 b20 b22 b23 b24 b26 b29 b33 b48 b49 b51 b61 b65 b67 b76 b77 b78 b86 b90 b102 b113 b125
