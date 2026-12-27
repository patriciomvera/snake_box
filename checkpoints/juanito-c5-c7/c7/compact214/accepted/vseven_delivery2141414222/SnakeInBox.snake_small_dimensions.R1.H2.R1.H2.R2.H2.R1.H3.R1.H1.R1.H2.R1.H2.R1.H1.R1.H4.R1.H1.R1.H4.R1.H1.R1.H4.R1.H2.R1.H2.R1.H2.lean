import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 120409073868827)) (leaf 38655893521)) (.fork (.fork (leaf 4489713) (leaf 1015176725534081272640691126410)) (leaf 52229017165851))) (.fork (.fork (.fork (leaf 4309361) (leaf 139105067163771)) (leaf 454113813233)) (.fork (leaf 55974555) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 134702322573365)) (leaf 50601672770)) (.fork (.fork (leaf 53565813) (leaf 1143928535577249675705230409806)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4440501) (leaf 747749031476021552104815771662)) (leaf 470893077275)) (.fork (leaf 57465681) (leaf 105015105904807))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 131403384971431)) (leaf 43891023967)) (.fork (.fork (leaf 4538837) (leaf 1084509830362490931464203583542)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4407799) (leaf 141304224751857)) (leaf 462973264647)) (.fork (leaf 56695539) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 138003676356763)) (leaf 437468783299)) (.fork (.fork (leaf 55056939) (leaf 1252872095844639916863203786938)) (leaf 69825364353055))) (.fork (.fork (.fork (leaf 4456945) (leaf 911196409186092210183895384112)) (leaf 7147429601283)) (.fork (leaf 58384657) (leaf 113809185431687))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)) (by decide +kernel))⟩,(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 128108474212521)) (leaf 42280214599)) (.fork (.fork (leaf 4522395) (leaf 1064700371882249584611865772078)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4407727) (leaf 141300197744801)) (leaf 457335431929)) (.fork (leaf 56335047) (leaf 95115071070253)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 137997233135739)) (leaf 53286355050)) (.fork (.fork (leaf 54532587) (leaf 1198399711211152762293703704676)) (leaf 66527500755017))) (.fork (.fork (.fork (leaf 4456879) (leaf 827006209981051255601953849358)) (leaf 475188568873)) (.fork (leaf 57990033) (leaf 109411004637315))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 132506789159081)) (leaf 47380054034)) (.fork (.fork (leaf 5014110) (leaf 1129071441495734758279226654792)) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4424141) (leaf 141304358985975)) (leaf 466194883345)) (.fork (leaf 57056031) (leaf 99517816021045)))) (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 138005018534011)) (leaf 448207512287)) (.fork (leaf 55433817) (leaf 69827109511271))) (.fork (.fork (.fork (leaf 4473317) (leaf 990405230067978467210733617168)) (leaf 34636696870935)) (.fork (leaf 58384737) (leaf 114912858317001))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 11 22 6 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 125906229502117)) (leaf 40266702889)) (.fork (.fork (leaf 4506025) (leaf 1054795642494563965795006758954)) (leaf 53331750412305))) (.fork (.fork (.fork (leaf 4334095) (leaf 140204578660475)) (leaf 455724622579)) (.fork (leaf 56154801) (leaf 89619258433539)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 136903762043033)) (leaf 51944013910)) (.fork (.fork (leaf 54319569) (leaf 1163730740281207899548793618518)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4440549) (leaf 772530199529286403885239697432)) (leaf 473577759523)) (.fork (leaf 57662313) (leaf 106114751783085))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 132503030849709)) (leaf 45501833335)) (.fork (.fork (leaf 4555259) (leaf 1124119076801887445821395845190)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4424105) (leaf 141304358969537)) (leaf 464584073995)) (.fork (leaf 56875785) (leaf 99509896421429)))) (.fork (.fork (.fork (.fork (leaf 4260129) (leaf 138004481728715)) (leaf 443643552467)) (.fork (.fork (leaf 55253571) (leaf 1267728283084220674326203465856)) (leaf 69826438291535))) (.fork (.fork (.fork (leaf 4473257) (leaf 935920755438411884356153589818)) (leaf 22541129293829)) (.fork (leaf 58384695) (leaf 114912724033677))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 130304007577645)) (leaf 42817151055)) (.fork (.fork (leaf 4530727) (leaf 1079557465668652625655670014100)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4407759) (leaf 141303956283609)) (leaf 461496689413)) (.fork (leaf 56515293) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 138001528610971)) (leaf 54494462076)) (.fork (.fork (leaf 54860307) (leaf 1228109365533442170262822191216)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4456905) (leaf 871577492225609516479219892256)) (leaf 476799378221)) (.fork (leaf 58186665) (leaf 112706183635021))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 132507191861423)) (leaf 49259331630)) (.fork (.fork (leaf 5218380) (leaf 1138976170883411369896697168012)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4424193) (leaf 708149458509379421723259224078)) (leaf 467805692693)) (.fork (leaf 57236277) (leaf 101716972740661)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 139104127590573)) (leaf 452503003883)) (.fork (leaf 55794309) (leaf 72022507954179))) (.fork (.fork (.fork (leaf 4489627) (leaf 1010214688548219814063071363096)) (leaf 40133315338245)) (.fork (leaf 58384767) (leaf 118210990497927))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 62 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 124801751244899)) (leaf 39729766433)) (.fork (.fork (leaf 4497955) (leaf 1049843277800734667185862017064)) (leaf 53331750395921))) (.fork (.fork (.fork (leaf 4325729) (leaf 140204577906811)) (leaf 455456154355)) (.fork (leaf 56007327) (leaf 85218258313243)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 136903761928345)) (leaf 51407077454)) (.fork (.fork (leaf 53942691) (leaf 1158785629363652716748094996564)) (leaf 65427854876743))) (.fork (.fork (.fork (leaf 4440533) (leaf 747768376060085868192602570766)) (leaf 472235418401)) (.fork (leaf 57629541) (leaf 106114751766673))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 132503030833297)) (leaf 44964896879)) (.fork (.fork (leaf 4555189) (leaf 1104319288916514748262167855166)) (leaf 62125695672337))) (.fork (.fork (.fork (leaf 4424081) (leaf 141304224768245)) (leaf 463241732871)) (.fork (leaf 56728311) (leaf 99509627953189)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 138004481663099)) (leaf 440556167885)) (.fork (.fork (leaf 55220799) (leaf 1267728283084202655529647472768)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4465183) (leaf 911196409186092210184164016208)) (leaf 18144022454287)) (.fork (leaf 58384685) (leaf 113812943986823))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 129207986053219)) (leaf 42682916941)) (.fork (.fork (leaf 4522453) (leaf 1064700371882249584611865968782)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4407735) (leaf 141303956250817)) (leaf 460154348287)) (.fork (leaf 56367819) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 138001260109979)) (leaf 53823291506)) (.fork (.fork (leaf 54696447) (leaf 1223161534422098876556561989742)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4456895) (leaf 841863304062557165278745624596)) (leaf 475457037097)) (.fork (leaf 58022805) (leaf 109412615250051))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 132506789388489)) (leaf 48453926946)) (.fork (.fork (leaf 5021748) (leaf 1138976170883411369896696709196)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4424165) (leaf 673482905652448238364382052364)) (leaf 467537224469)) (.fork (leaf 57088803) (leaf 100616656707719)))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 138005287166179)) (leaf 451160662759)) (.fork (leaf 55614063) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4473337) (leaf 990414902064831194602836918288)) (leaf 34638307647519)) (.fork (leaf 58384761) (leaf 117111747322053))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 125908377247941)) (leaf 41206341687)) (.fork (.fork (leaf 4506085) (leaf 1064685864255900868649226977326)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 4407707) (leaf 140204578857083)) (leaf 457066963705)) (.fork (leaf 56187573) (leaf 91819355463811)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 136904835899593)) (leaf 52615184480)) (.fork (.fork (leaf 54499815) (leaf 1183547452611514839356069363806)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4456857) (leaf 817101480593356629586108497930)) (leaf 473846227747)) (.fork (leaf 57826173) (leaf 106115691372719))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 132505178579145)) (leaf 46843117578)) (.fork (.fork (leaf 4972590) (leaf 1129071441200555326253214793800)) (leaf 62127843434513))) (.fork (.fork (.fork (leaf 4424129) (leaf 141304358985919)) (leaf 464852542219)) (.fork (leaf 56908557) (leaf 99516876496949)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 138004750229731)) (leaf 445254361817)) (.fork (leaf 55401045) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4473289) (leaf 945862961526514563876414799934)) (leaf 26941189365777)) (.fork (leaf 58384719) (leaf 114912724066501))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(endC h 38 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 130307497500845)) (leaf 43488321625)) (.fork (.fork (leaf 4538779) (leaf 1084509830141125496230477217846)) (leaf 57728186064937))) (.fork (.fork (.fork (leaf 4407779) (leaf 141304224686273)) (leaf 461765157637)) (.fork (leaf 56548065) (leaf 97318390243373)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 138003407855771)) (leaf 435857973953)) (.fork (.fork (leaf 54893079) (leaf 1242968575382764907675556429942)) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4456927) (leaf 871577492225609516479488393296)) (leaf 478275953455)) (.fork (leaf 58219437) (leaf 112707257475149))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [24, 28, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 133606435217507)) (leaf 50064736314)) (.fork (.fork (leaf 53002939) (leaf 1143928535060736335292688089166)) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 4440475) (leaf 737863646672391243276268879882)) (leaf 470624609051)) (.fork (leaf 57269049) (leaf 103915996749877)))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 139105066770555)) (leaf 452771472107)) (.fork (leaf 55827081) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4489645) (leaf 1010224360840251973481186525208)) (leaf 44535523155985)) (.fork (leaf 38118957065) (leaf 119311307448473))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 124801482793059)) (leaf 39058595863)) (.fork (.fork (leaf 4489729) (leaf 1049828770395719859609753681960)) (leaf 53328528793617))) (.fork (.fork (.fork (leaf 4325689) (leaf 139105067229307)) (leaf 454248047345)) (.fork (leaf 55990941) (leaf 85214231765019)))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 134705544077493)) (leaf 51004375112)) (.fork (.fork (leaf 53582199) (leaf 1158778375661147563935220793428)) (leaf 65427854876711))) (.fork (.fork (.fork (leaf 4440525) (leaf 747768376060022817247728025614)) (leaf 472101184289)) (.fork (leaf 57613155) (leaf 106113677861009))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 131404458746027)) (leaf 44562194537)) (.fork (.fork (leaf 4555177) (leaf 1104319288879598739917588643902)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 4407803) (leaf 141304224768237)) (leaf 463107498759)) (.fork (leaf 56711925) (leaf 97318524526761)))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 138004481400955)) (leaf 440421933773)) (.fork (.fork (leaf 55073325) (leaf 1267728283010415679234809266304)) (leaf 69825364418591))) (.fork (.fork (.fork (leaf 4456961) (leaf 911196409186092210184163819568)) (leaf 11545476112387)) (.fork (leaf 58384671) (leaf 113811198697607))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(endC h 14 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 128108474425541)) (leaf 42548682827)) (.fork (.fork (leaf 4522433) (leaf 1064700371882249584611865968686)) (leaf 53332689936415))) (.fork (.fork (.fork (leaf 4407731) (leaf 141303956185305)) (leaf 460020114175)) (.fork (leaf 56351433) (leaf 95119231787051)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 138001260044443)) (leaf 53689057392)) (.fork (.fork (leaf 54680061) (leaf 1208304440598833875861399470184)) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4456887) (leaf 836910939368709853920291733522)) (leaf 475322802985)) (.fork (leaf 58006419) (leaf 109411541508227))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 132506789388457)) (leaf 48051224604)) (.fork (.fork (leaf 5014111) (leaf 1129071441495734758279361364040)) (leaf 62128917192777))) (.fork (.fork (.fork (leaf 4424149) (leaf 653673446877058986333161201670)) (leaf 466329117457)) (.fork (leaf 57072417) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 4276537) (leaf 138005018599603)) (leaf 451026428647)) (.fork (leaf 55450203) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4473321) (leaf 990414901474535384244131266576)) (leaf 34636831121435)) (.fork (leaf 58384753) (leaf 117110136316053))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 125907840344261)) (leaf 40669405231)) (.fork (.fork (leaf 4506027) (leaf 1059748007188411278803332268172)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4407687) (leaf 140204578791547)) (leaf 455858856691)) (.fork (leaf 56171187) (leaf 91818818592899)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 136904835899561)) (leaf 52212482138)) (.fork (.fork (leaf 54335955) (leaf 1163737994057491022557568221270)) (leaf 66524279136309))) (.fork (.fork (.fork (leaf 4456849) (leaf 812149115899509319876720771140)) (leaf 473711993635)) (.fork (leaf 57809787) (leaf 106115557138605))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 132505178579089)) (leaf 45636067449)) (.fork (.fork (leaf 4563499) (leaf 1129066605497276867736515969096)) (leaf 62127843418129))) (.fork (.fork (.fork (leaf 4424109) (leaf 141304358969585)) (leaf 464718308107)) (.fork (leaf 56892171) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 138004616012003)) (leaf 445120127705)) (.fork (.fork (leaf 55269957) (leaf 1267728283084220674327277469824)) (leaf 69826572574823))) (.fork (.fork (.fork (leaf 4473267) (leaf 940910596906454227163330347068)) (leaf 25840603766799)) (.fork (leaf 58384713) (leaf 114912724066449))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨⟨(monoC true 14 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩,⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 130306155323469)) (leaf 42951385169)) (.fork (.fork (leaf 4538769) (leaf 1084492905179650891422031331382)) (leaf 57728185999369))) (.fork (.fork (.fork (leaf 4407767) (leaf 141303956299993)) (leaf 461630923525)) (.fork (leaf 56531679) (leaf 97318389293101)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 138003407790235)) (leaf 54628696190)) (.fork (.fork (leaf 54876693) (leaf 1242968575345848894931856703606)) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4456911) (leaf 871577492225609516479488327712)) (leaf 476933612333)) (.fork (leaf 58203051) (leaf 112707257376845))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 133606032564323)) (leaf 49796268086)) (.fork (.fork (leaf 5218911) (leaf 1143923699357457876775989264462)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4432411) (leaf 713101823203226734181090525200)) (leaf 470490374939)) (.fork (leaf 57252663) (leaf 101716973658265)))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 139105066262651)) (leaf 452637237995)) (.fork (leaf 55810695) (leaf 76425118900227))) (.fork (.fork (.fork (leaf 4489643) (leaf 1010224360840220446634527490072)) (leaf 40134925950981)) (.fork (leaf 58399683) (leaf 119307280507029))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 124802288115811)) (leaf 40132468775)) (.fork (.fork (leaf 4506001) (leaf 1049843277800734667185996234792)) (leaf 53331750395977))) (.fork (.fork (.fork (leaf 4325757) (leaf 140204578398331)) (leaf 455590388467)) (.fork (leaf 56138415) (leaf 87421576536091)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 136903762026649)) (leaf 51809779796)) (.fork (.fork (leaf 53959077) (leaf 1158785629363652716749034913876)) (leaf 65428391780451))) (.fork (.fork (.fork (leaf 4440547) (leaf 767577834835439090877182820374)) (leaf 472369652513)) (.fork (leaf 57645927) (leaf 106114751766697))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 132503030833321)) (leaf 45099130993)) (.fork (.fork (leaf 4555249) (leaf 1109252612881106658073752371264)) (leaf 62125695672361))) (.fork (.fork (.fork (leaf 4424089) (leaf 141304358904001)) (leaf 464449839883)) (.fork (leaf 56744697) (leaf 99509627953203)))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 138004481728683)) (leaf 443509318355)) (.fork (.fork (leaf 55237185) (leaf 1267728283084220669928156954752)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4473241) (leaf 931005867666333557036501762136)) (leaf 18144022454295)) (.fork (leaf 58384687) (leaf 114912724033613))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 22 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 14 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(endC h 22 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 130303738617901)) (leaf 42686259806)) (.fork (.fork (leaf 4522497) (leaf 1074605100974805312646807699506)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4407751) (leaf 141303956250857)) (leaf 460288582399)) (.fork (leaf 56498907) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 138001394393243)) (leaf 54225993848)) (.fork (.fork (leaf 54712833) (leaf 1223161534459014884902751813742)) (leaf 68725987057749))) (.fork (.fork (.fork (leaf 4456897) (leaf 841863304062557166928214392852)) (leaf 476665144109)) (.fork (leaf 58039191) (leaf 112706183602251))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 132507057627309)) (leaf 48856629288)) (.fork (.fork (leaf 5021876) (leaf 1138976170883411369896697167948)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4424177) (leaf 688339999733990169691568619526)) (leaf 467671458581)) (.fork (leaf 57105189) (leaf 100617059360903)))) (.fork (.fork (.fork (.fork (leaf 4292897) (leaf 139100905971885)) (leaf 451294896871)) (.fork (leaf 55777923) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4489617) (leaf 990414902064898750246514917392)) (leaf 37933755179011)) (.fork (leaf 58384765) (leaf 118207768879239))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 13 26 7 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 127008827564131)) (leaf 41743278143)) (.fork (.fork (leaf 4522393) (leaf 1064700371882249584611597336622)) (leaf 53332287348821))) (.fork (.fork (.fork (leaf 4407723) (leaf 140204713140347)) (leaf 457201197817)) (.fork (leaf 56318661) (leaf 95115071037483)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 136905641205941)) (leaf 52883652708)) (.fork (.fork (leaf 54516201) (leaf 1193447346517305449837751713954)) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4456873) (leaf 827006209981051255601953816590)) (leaf 473980461859)) (.fork (leaf 57842559) (leaf 107211444477955))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 132505178595533)) (leaf 47245819920)) (.fork (.fork (leaf 4972718) (leaf 1129071441495703231432567619656)) (leaf 62127843434573))) (.fork (.fork (.fork (leaf 4424137) (leaf 141304358985967)) (leaf 466060649233)) (.fork (leaf 56924943) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 138005018271867)) (leaf 448073278175)) (.fork (leaf 55417431) (leaf 69826975162455))) (.fork (.fork (.fork (leaf 4473315) (leaf 965653078595662189055595044870)) (leaf 31339772813353)) (.fork (leaf 58384725) (leaf 114912858316945))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 131403384971311)) (leaf 43756789853)) (.fork (.fork (leaf 4538825) (leaf 1084509830362490931463398277174)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4407791) (leaf 141304224751809)) (leaf 461899391749)) (.fork (leaf 56564451) (leaf 97318390276241)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 138003542139035)) (leaf 437334549187)) (.fork (.fork (leaf 55040553) (leaf 1247918824308831417896466317432)) (leaf 69823216672799))) (.fork (.fork (.fork (leaf 4456937) (leaf 911196409186092209084383756336)) (leaf 478410187567)) (.fork (leaf 58383297) (leaf 112711552868493))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,(incC true 20 41 9 (by decide +kernel))⟩,⟨(monoC true 21 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 134702322327605)) (leaf 50467438656)) (.fork (.fork (leaf 53188935) (leaf 1143928535577249675704961974350)) (leaf 62129856913511))) (.fork (.fork (.fork (leaf 4440493) (leaf 742796666782183246296282071052)) (leaf 470758843163)) (.fork (leaf 57285435) (leaf 105015105904687)))) (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 139105067032699)) (leaf 453979579121)) (.fork (leaf 55958169) (leaf 83022725570691))) (.fork (.fork (.fork (leaf 4489665) (leaf 1010224360840251973481320742936)) (leaf 52228882915351)) (.fork (leaf 38521659407) (leaf 119311441666201))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [51, 52, 55, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 120409073868827)) (leaf 38655893521)) (.fork (.fork (leaf 4489713) (leaf 1015176725534081272640691126410)) (leaf 52229017165851))) (.fork (.fork (.fork (leaf 4309361) (leaf 139105067163771)) (leaf 454113813233)) (.fork (leaf 55974555) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 134702322573365)) (leaf 50601672770)) (.fork (.fork (leaf 53565813) (leaf 1143928535577249675705230409806)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4440501) (leaf 747749031476021552104815771662)) (leaf 470893077275)) (.fork (leaf 57465681) (leaf 105015105904807))))) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 131403384971431)) (leaf 43891023967)) (.fork (.fork (leaf 4538837) (leaf 1084509830362490931464203583542)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4407799) (leaf 141304224751857)) (leaf 462973264647)) (.fork (leaf 56695539) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 138003676356763)) (leaf 437468783299)) (.fork (.fork (leaf 55056939) (leaf 1252872095844639916863203786938)) (leaf 69825364353055))) (.fork (.fork (.fork (leaf 4456945) (leaf 911196409186092210183895384112)) (leaf 7147429601283)) (.fork (leaf 58384657) (leaf 113809185431687)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 128108474212521)) (leaf 42280214599)) (.fork (.fork (leaf 4522395) (leaf 1064700371882249584611865772078)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4407727) (leaf 141300197744801)) (leaf 457335431929)) (.fork (leaf 56335047) (leaf 95115071070253)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 137997233135739)) (leaf 53286355050)) (.fork (.fork (leaf 54532587) (leaf 1198399711211152762293703704676)) (leaf 66527500755017))) (.fork (.fork (.fork (leaf 4456879) (leaf 827006209981051255601953849358)) (leaf 475188568873)) (.fork (leaf 57990033) (leaf 109411004637315))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 132506789159081)) (leaf 47380054034)) (.fork (.fork (leaf 5014110) (leaf 1129071441495734758279226654792)) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4424141) (leaf 141304358985975)) (leaf 466194883345)) (.fork (leaf 57056031) (leaf 99517816021045)))) (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 138005018534011)) (leaf 448207512287)) (.fork (leaf 55433817) (leaf 69827109511271))) (.fork (.fork (.fork (leaf 4473317) (leaf 990405230067978467210733617168)) (leaf 34636696870935)) (.fork (leaf 58384737) (leaf 114912858317001))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 125906229502117)) (leaf 40266702889)) (.fork (.fork (leaf 4506025) (leaf 1054795642494563965795006758954)) (leaf 53331750412305))) (.fork (.fork (.fork (leaf 4334095) (leaf 140204578660475)) (leaf 455724622579)) (.fork (leaf 56154801) (leaf 89619258433539)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 136903762043033)) (leaf 51944013910)) (.fork (.fork (leaf 54319569) (leaf 1163730740281207899548793618518)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4440549) (leaf 772530199529286403885239697432)) (leaf 473577759523)) (.fork (leaf 57662313) (leaf 106114751783085))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 132503030849709)) (leaf 45501833335)) (.fork (.fork (leaf 4555259) (leaf 1124119076801887445821395845190)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4424105) (leaf 141304358969537)) (leaf 464584073995)) (.fork (leaf 56875785) (leaf 99509896421429)))) (.fork (.fork (.fork (.fork (leaf 4260129) (leaf 138004481728715)) (leaf 443643552467)) (.fork (.fork (leaf 55253571) (leaf 1267728283084220674326203465856)) (leaf 69826438291535))) (.fork (.fork (.fork (leaf 4473257) (leaf 935920755438411884356153589818)) (leaf 22541129293829)) (.fork (leaf 58384695) (leaf 114912724033677)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 130304007577645)) (leaf 42817151055)) (.fork (.fork (leaf 4530727) (leaf 1079557465668652625655670014100)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4407759) (leaf 141303956283609)) (leaf 461496689413)) (.fork (leaf 56515293) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 138001528610971)) (leaf 54494462076)) (.fork (.fork (leaf 54860307) (leaf 1228109365533442170262822191216)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4456905) (leaf 871577492225609516479219892256)) (leaf 476799378221)) (.fork (leaf 58186665) (leaf 112706183635021))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 132507191861423)) (leaf 49259331630)) (.fork (.fork (leaf 5218380) (leaf 1138976170883411369896697168012)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4424193) (leaf 708149458509379421723259224078)) (leaf 467805692693)) (.fork (leaf 57236277) (leaf 101716972740661)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 139104127590573)) (leaf 452503003883)) (.fork (leaf 55794309) (leaf 72022507954179))) (.fork (.fork (.fork (leaf 4489627) (leaf 1010214688548219814063071363096)) (leaf 40133315338245)) (.fork (leaf 58384767) (leaf 118210990497927)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 124801751244899)) (leaf 39729766433)) (.fork (.fork (leaf 4497955) (leaf 1049843277800734667185862017064)) (leaf 53331750395921))) (.fork (.fork (.fork (leaf 4325729) (leaf 140204577906811)) (leaf 455456154355)) (.fork (leaf 56007327) (leaf 85218258313243)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 136903761928345)) (leaf 51407077454)) (.fork (.fork (leaf 53942691) (leaf 1158785629363652716748094996564)) (leaf 65427854876743))) (.fork (.fork (.fork (leaf 4440533) (leaf 747768376060085868192602570766)) (leaf 472235418401)) (.fork (leaf 57629541) (leaf 106114751766673))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 132503030833297)) (leaf 44964896879)) (.fork (.fork (leaf 4555189) (leaf 1104319288916514748262167855166)) (leaf 62125695672337))) (.fork (.fork (.fork (leaf 4424081) (leaf 141304224768245)) (leaf 463241732871)) (.fork (leaf 56728311) (leaf 99509627953189)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 138004481663099)) (leaf 440556167885)) (.fork (.fork (leaf 55220799) (leaf 1267728283084202655529647472768)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4465183) (leaf 911196409186092210184164016208)) (leaf 18144022454287)) (.fork (leaf 58384685) (leaf 113812943986823)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 129207986053219)) (leaf 42682916941)) (.fork (.fork (leaf 4522453) (leaf 1064700371882249584611865968782)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4407735) (leaf 141303956250817)) (leaf 460154348287)) (.fork (leaf 56367819) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 138001260109979)) (leaf 53823291506)) (.fork (.fork (leaf 54696447) (leaf 1223161534422098876556561989742)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4456895) (leaf 841863304062557165278745624596)) (leaf 475457037097)) (.fork (leaf 58022805) (leaf 109412615250051))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 132506789388489)) (leaf 48453926946)) (.fork (.fork (leaf 5021748) (leaf 1138976170883411369896696709196)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4424165) (leaf 673482905652448238364382052364)) (leaf 467537224469)) (.fork (leaf 57088803) (leaf 100616656707719)))) (.fork (.fork (.fork (.fork (leaf 4292881) (leaf 138005287166179)) (leaf 451160662759)) (.fork (leaf 55614063) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4473337) (leaf 990414902064831194602836918288)) (leaf 34638307647519)) (.fork (leaf 58384761) (leaf 117111747322053))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 125908377247941)) (leaf 41206341687)) (.fork (.fork (leaf 4506085) (leaf 1064685864255900868649226977326)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 4407707) (leaf 140204578857083)) (leaf 457066963705)) (.fork (leaf 56187573) (leaf 91819355463811)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 136904835899593)) (leaf 52615184480)) (.fork (.fork (leaf 54499815) (leaf 1183547452611514839356069363806)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4456857) (leaf 817101480593356629586108497930)) (leaf 473846227747)) (.fork (leaf 57826173) (leaf 106115691372719))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 132505178579145)) (leaf 46843117578)) (.fork (.fork (leaf 4972590) (leaf 1129071441200555326253214793800)) (leaf 62127843434513))) (.fork (.fork (.fork (leaf 4424129) (leaf 141304358985919)) (leaf 464852542219)) (.fork (leaf 56908557) (leaf 99516876496949)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 138004750229731)) (leaf 445254361817)) (.fork (leaf 55401045) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4473289) (leaf 945862961526514563876414799934)) (leaf 26941189365777)) (.fork (leaf 58384719) (leaf 114912724066501)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 130307497500845)) (leaf 43488321625)) (.fork (.fork (leaf 4538779) (leaf 1084509830141125496230477217846)) (leaf 57728186064937))) (.fork (.fork (.fork (leaf 4407779) (leaf 141304224686273)) (leaf 461765157637)) (.fork (leaf 56548065) (leaf 97318390243373)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 138003407855771)) (leaf 435857973953)) (.fork (.fork (leaf 54893079) (leaf 1242968575382764907675556429942)) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4456927) (leaf 871577492225609516479488393296)) (leaf 478275953455)) (.fork (leaf 58219437) (leaf 112707257475149))))) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 133606435217507)) (leaf 50064736314)) (.fork (.fork (leaf 53002939) (leaf 1143928535060736335292688089166)) (leaf 62129856897103))) (.fork (.fork (.fork (leaf 4440475) (leaf 737863646672391243276268879882)) (leaf 470624609051)) (.fork (leaf 57269049) (leaf 103915996749877)))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 139105066770555)) (leaf 452771472107)) (.fork (leaf 55827081) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4489645) (leaf 1010224360840251973481186525208)) (leaf 44535523155985)) (.fork (leaf 38118957065) (leaf 119311307448473))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 124801482793059)) (leaf 39058595863)) (.fork (.fork (leaf 4489729) (leaf 1049828770395719859609753681960)) (leaf 53328528793617))) (.fork (.fork (.fork (leaf 4325689) (leaf 139105067229307)) (leaf 454248047345)) (.fork (leaf 55990941) (leaf 85214231765019)))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 134705544077493)) (leaf 51004375112)) (.fork (.fork (leaf 53582199) (leaf 1158778375661147563935220793428)) (leaf 65427854876711))) (.fork (.fork (.fork (leaf 4440525) (leaf 747768376060022817247728025614)) (leaf 472101184289)) (.fork (leaf 57613155) (leaf 106113677861009))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 131404458746027)) (leaf 44562194537)) (.fork (.fork (leaf 4555177) (leaf 1104319288879598739917588643902)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 4407803) (leaf 141304224768237)) (leaf 463107498759)) (.fork (leaf 56711925) (leaf 97318524526761)))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 138004481400955)) (leaf 440421933773)) (.fork (.fork (leaf 55073325) (leaf 1267728283010415679234809266304)) (leaf 69825364418591))) (.fork (.fork (.fork (leaf 4456961) (leaf 911196409186092210184163819568)) (leaf 11545476112387)) (.fork (leaf 58384671) (leaf 113811198697607)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 128108474425541)) (leaf 42548682827)) (.fork (.fork (leaf 4522433) (leaf 1064700371882249584611865968686)) (leaf 53332689936415))) (.fork (.fork (.fork (leaf 4407731) (leaf 141303956185305)) (leaf 460020114175)) (.fork (leaf 56351433) (leaf 95119231787051)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 138001260044443)) (leaf 53689057392)) (.fork (.fork (leaf 54680061) (leaf 1208304440598833875861399470184)) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4456887) (leaf 836910939368709853920291733522)) (leaf 475322802985)) (.fork (leaf 58006419) (leaf 109411541508227))))) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 132506789388457)) (leaf 48051224604)) (.fork (.fork (leaf 5014111) (leaf 1129071441495734758279361364040)) (leaf 62128917192777))) (.fork (.fork (.fork (leaf 4424149) (leaf 653673446877058986333161201670)) (leaf 466329117457)) (.fork (leaf 57072417) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 4276537) (leaf 138005018599603)) (leaf 451026428647)) (.fork (leaf 55450203) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4473321) (leaf 990414901474535384244131266576)) (leaf 34636831121435)) (.fork (leaf 58384753) (leaf 117110136316053))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 125907840344261)) (leaf 40669405231)) (.fork (.fork (leaf 4506027) (leaf 1059748007188411278803332268172)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4407687) (leaf 140204578791547)) (leaf 455858856691)) (.fork (leaf 56171187) (leaf 91818818592899)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 136904835899561)) (leaf 52212482138)) (.fork (.fork (leaf 54335955) (leaf 1163737994057491022557568221270)) (leaf 66524279136309))) (.fork (.fork (.fork (leaf 4456849) (leaf 812149115899509319876720771140)) (leaf 473711993635)) (.fork (leaf 57809787) (leaf 106115557138605))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 132505178579089)) (leaf 45636067449)) (.fork (.fork (leaf 4563499) (leaf 1129066605497276867736515969096)) (leaf 62127843418129))) (.fork (.fork (.fork (leaf 4424109) (leaf 141304358969585)) (leaf 464718308107)) (.fork (leaf 56892171) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 138004616012003)) (leaf 445120127705)) (.fork (.fork (leaf 55269957) (leaf 1267728283084220674327277469824)) (leaf 69826572574823))) (.fork (.fork (.fork (leaf 4473267) (leaf 940910596906454227163330347068)) (leaf 25840603766799)) (.fork (leaf 58384713) (leaf 114912724066449)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 130306155323469)) (leaf 42951385169)) (.fork (.fork (leaf 4538769) (leaf 1084492905179650891422031331382)) (leaf 57728185999369))) (.fork (.fork (.fork (leaf 4407767) (leaf 141303956299993)) (leaf 461630923525)) (.fork (leaf 56531679) (leaf 97318389293101)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 138003407790235)) (leaf 54628696190)) (.fork (.fork (leaf 54876693) (leaf 1242968575345848894931856703606)) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4456911) (leaf 871577492225609516479488327712)) (leaf 476933612333)) (.fork (leaf 58203051) (leaf 112707257376845))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 133606032564323)) (leaf 49796268086)) (.fork (.fork (leaf 5218911) (leaf 1143923699357457876775989264462)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4432411) (leaf 713101823203226734181090525200)) (leaf 470490374939)) (.fork (leaf 57252663) (leaf 101716973658265)))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 139105066262651)) (leaf 452637237995)) (.fork (leaf 55810695) (leaf 76425118900227))) (.fork (.fork (.fork (leaf 4489643) (leaf 1010224360840220446634527490072)) (leaf 40134925950981)) (.fork (leaf 58399683) (leaf 119307280507029)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 124802288115811)) (leaf 40132468775)) (.fork (.fork (leaf 4506001) (leaf 1049843277800734667185996234792)) (leaf 53331750395977))) (.fork (.fork (.fork (leaf 4325757) (leaf 140204578398331)) (leaf 455590388467)) (.fork (leaf 56138415) (leaf 87421576536091)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 136903762026649)) (leaf 51809779796)) (.fork (.fork (leaf 53959077) (leaf 1158785629363652716749034913876)) (leaf 65428391780451))) (.fork (.fork (.fork (leaf 4440547) (leaf 767577834835439090877182820374)) (leaf 472369652513)) (.fork (leaf 57645927) (leaf 106114751766697))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 132503030833321)) (leaf 45099130993)) (.fork (.fork (leaf 4555249) (leaf 1109252612881106658073752371264)) (leaf 62125695672361))) (.fork (.fork (.fork (leaf 4424089) (leaf 141304358904001)) (leaf 464449839883)) (.fork (leaf 56744697) (leaf 99509627953203)))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 138004481728683)) (leaf 443509318355)) (.fork (.fork (leaf 55237185) (leaf 1267728283084220669928156954752)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4473241) (leaf 931005867666333557036501762136)) (leaf 18144022454295)) (.fork (leaf 58384687) (leaf 114912724033613)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 130303738617901)) (leaf 42686259806)) (.fork (.fork (leaf 4522497) (leaf 1074605100974805312646807699506)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4407751) (leaf 141303956250857)) (leaf 460288582399)) (.fork (leaf 56498907) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 138001394393243)) (leaf 54225993848)) (.fork (.fork (leaf 54712833) (leaf 1223161534459014884902751813742)) (leaf 68725987057749))) (.fork (.fork (.fork (leaf 4456897) (leaf 841863304062557166928214392852)) (leaf 476665144109)) (.fork (leaf 58039191) (leaf 112706183602251))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 132507057627309)) (leaf 48856629288)) (.fork (.fork (leaf 5021876) (leaf 1138976170883411369896697167948)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4424177) (leaf 688339999733990169691568619526)) (leaf 467671458581)) (.fork (leaf 57105189) (leaf 100617059360903)))) (.fork (.fork (.fork (.fork (leaf 4292897) (leaf 139100905971885)) (leaf 451294896871)) (.fork (leaf 55777923) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4489617) (leaf 990414902064898750246514917392)) (leaf 37933755179011)) (.fork (leaf 58384765) (leaf 118207768879239))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 127008827564131)) (leaf 41743278143)) (.fork (.fork (leaf 4522393) (leaf 1064700371882249584611597336622)) (leaf 53332287348821))) (.fork (.fork (.fork (leaf 4407723) (leaf 140204713140347)) (leaf 457201197817)) (.fork (leaf 56318661) (leaf 95115071037483)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 136905641205941)) (leaf 52883652708)) (.fork (.fork (leaf 54516201) (leaf 1193447346517305449837751713954)) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4456873) (leaf 827006209981051255601953816590)) (leaf 473980461859)) (.fork (leaf 57842559) (leaf 107211444477955))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 132505178595533)) (leaf 47245819920)) (.fork (.fork (leaf 4972718) (leaf 1129071441495703231432567619656)) (leaf 62127843434573))) (.fork (.fork (.fork (leaf 4424137) (leaf 141304358985967)) (leaf 466060649233)) (.fork (leaf 56924943) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 138005018271867)) (leaf 448073278175)) (.fork (leaf 55417431) (leaf 69826975162455))) (.fork (.fork (.fork (leaf 4473315) (leaf 965653078595662189055595044870)) (leaf 31339772813353)) (.fork (leaf 58384725) (leaf 114912858316945)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 131403384971311)) (leaf 43756789853)) (.fork (.fork (leaf 4538825) (leaf 1084509830362490931463398277174)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4407791) (leaf 141304224751809)) (leaf 461899391749)) (.fork (leaf 56564451) (leaf 97318390276241)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 138003542139035)) (leaf 437334549187)) (.fork (.fork (leaf 55040553) (leaf 1247918824308831417896466317432)) (leaf 69823216672799))) (.fork (.fork (.fork (leaf 4456937) (leaf 911196409186092209084383756336)) (leaf 478410187567)) (.fork (leaf 58383297) (leaf 112711552868493))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 134702322327605)) (leaf 50467438656)) (.fork (.fork (leaf 53188935) (leaf 1143928535577249675704961974350)) (leaf 62129856913511))) (.fork (.fork (.fork (leaf 4440493) (leaf 742796666782183246296282071052)) (leaf 470758843163)) (.fork (leaf 57285435) (leaf 105015105904687)))) (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 139105067032699)) (leaf 453979579121)) (.fork (leaf 55958169) (leaf 83022725570691))) (.fork (.fork (.fork (leaf 4489665) (leaf 1010224360840251973481320742936)) (leaf 52228882915351)) (.fork (leaf 38521659407) (leaf 119311441666201))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x10ec204825104aa0af416781c503920b2c16081d3037e07640db81af0b06058c13a815d02ae0544136858b0b0a092c23f84010af615fc2c0823d047e075416981eb03ea09ec2b982cd02e206b415882c505120694126819d032a06340c282910b0e08dc17d82ef0692090c11d82570816113422283b3089e154405a80c90176039404a80cd01b213ec27f852f076212441ea851a8b0f000400382f7004200d410485870446112c208843304ae090c129834d0b120ccc1a284ca8b0b000400580090026000c006837306ea0ddc1bc838306f60df41c483cf002a08b41178231046608d4120813d04ba09840a18265028e09a40a5814f02aa056c0b0803f03fa07ec0ee8579026a04dc1dc82ad033a06540c6818502fa0a2c2c2857f08fa15b411e808d04f602ec0b8828301520a2411f817b093e060c0c5819303360aac0d6857305aa095c1a4834b046e08ec2be83b50a051616000800b0026000c006800700220dcc1ba837706f20e0c201837b06fa0e241e78015045a08bc1188233046a090409e825d04c2050c132814704d2052c0a7815502b605840b3816f050e07f42bc8135026e0ee40ea82d30ae606b4155819b0326062c0c1817b051e0a240b8827b047a116422a858504ae113c2bb858d046e0bec17782430476102c22283b30aa202d406480bb01ca025406c851b07aa14ba2c6c0210412161a2c2c01503fa15e409a813707720d241a582370b0a08ec2be8095076a02ec05485028b17000400580090026000c006837306ea0ddc1bc8383070a0e1c1bd837d07120f3c00a822d045e08c41198235048204f412e8261028609940a382690296053c0aa815b02c200fc0fe81fb03ba15e409a813707721224243824b047a1404156827b011a06740b880bb032a0a24054818d02f606140c1817d03160a2c0c98283033608fc15584a9035a15cc16a825706920d2c11b823b0afa0ed428145838002002c0048013000600341bc8385079e09040b48171051205ec0c1818b0326066c2c181ad0ae607542c5857f0912121c125823d055a09f40ce8173032a0a2c0c6818502f9162e000800b0012004c001800d06f20e141e7824108fe11f4125823d055a09f40ce8173032a0a2c0c6818502f9160e000800b000600341bc8385079e09040d282ab033a092c0ca8401031a08f40c2827d02fa0a2c0b945878002002c0048013000600341b9837506ee0de41c1837b06fa0e241e78015007608b41178231046608d4120813d04ba09840a18265028e09a40a5814f02aa056c0b081fd0aea15e409a8137077215f428280a9019e03a408481230176039408281190256023404a80a1019203fc081810f023e15b42c38489080215ec2bf8581047a08fc0ea82d303e607d40fb827b0ae60b340b881ad05620b1414481a5049a05ec0ce8183032a062c0c6829d030a05f4148828b02e609f413a8583092a095c1a5823b07660ed42c582290a3e147424883b109f1162e00380110806103c00a81fd0af204d409b83b90b12090c205842d0a5a15441fc84410aba14722c4c579026a04dc1d58351069a139a2c1c007002200140078403007e15e409b856b04a6160c22782590aa20b6420582df0486096c19b833306d613841c884e48b0f000400580090026000c006800700220dcc1ba837706f20e0c1c2838708060dec1be8389079e0074116822f046208cc11a8241027a0974130814304ca051c134814b029e05540ad816102ce05bc14381790302062401f85750af204d409b83b90496140422b8459090e11542bf81d505a615cc16681ad05620b14155824d0336064c14d818b030605ec147828902e20a040b4823f04ea149c102858103e207dc2c2834b04ae125422782530b06154412c840b081a0b64121824705be0ccc186825b06ca13622c2c579026a04dc1dc823b07660ed428d4583800e004400284030af204d409b83a9075615ac129844f06b61544275840d06ae091a2c0c0090026077c16e82d904b6114412c457f8012004c01f81fb03b60b6c16f825908a2096a2bec0010016000c0068005001e0dcc1ba837706f20e0c1c2837b06fa0e241e7822d045e08c41198235048204f412e8261028609940a382690296053c0aa815b02c2059c2bc839b078e109c1d1823f025e0a0410b8289027205ec0c1818b0326066c2bd824b055606b415981b50ae609340de81d5057e076c16381df04a607cc19c833509c60cfc26f457b8002002c0048013000600341b9837506ee0de41c1837b06fa0e241e7822d045e08c41198235048204f412e8261028609940a382690296053c0aa815b02c200fc0fd847f0912100411e827b05060a2c0be8185031a06540ce81a5035a15cc0ea81db05b60b7c12c845104b515e609981308aef1134225824305f608da2bac0010016000c006837306ea0ddc1bc8383070a0dec1be8389079e08b41178231046608d4120813d04ba09840a18265028e09a40a5814f02aa056c0b0816702de0a1c0bc8181031206440cc81a30552066c12581930802062c11e818304f605ec14481708ae7001c0088403080e06d415c81bd049e0afc21d81c7059a09522b8c0070022101420381c10582071c12882cd087a09522b7c0090026001c0088405080e11c4232825504a20b340e382be8adb000400580090026000c006838706f60df423f847d0a01) (q (ReplayFast.packedGroup 3 0x101c1bd837d07120f3c116822f046208cc11a8241027a0974130814304ca051c134814b029e05540ad81610aea06ac2bc824f056e06f42c181c90ade15c412581bf057206b4155819b0326062c0c1817b051205c413d823d08de118c12a8251059a071c15f45838012004c0038011080e00fc0fd81dd03ae073c16781d504aa120c246857e8af3000400580090026000c00680070022003c1b9837506ee0de41c1838508061014203837b06fa0e241e78015045a08bc1188233046a090409e825d04c2050c132814704d2052c0a7815502b6058401f81fd03f607740eb8575035606cc0dd8579026a04dc1dc841d082a) (ReplayFast.packedGroup 2 0x800b0012004c001800d000e00441c3840f06f60df41c483cf0af215d40ea856d0afe12342458489090e153c28080ef020a03e22b6c0010016002400980070022103c1c483cf0af2120c240856d0a9e03e408280ee8aeb000400580090026000c006800700220dcc1ba837706f20e0c1c28403080a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x20000000100002000000000001201008100000080000000010600000081010220 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000100002000000000001201008100000080000000010600000081010220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x7240b880b501de0b04144854f037e10240db81af055a06740ca818d030a05f4148828b048605cc205827d0aa2058c208815d046e09c40a7826a8ae300040058003001a001c0088005001e0dcc1bb837905c20e1420283cf025a04c410b8241026a04dc09c83a9074a15fc12585710ae609440e482c1037e06dc0d782ad033a06540c6818502fa0a2c0b9857b038e15e42ba8325067215f402d806d00ba01bc021805f097e0e4c25e457d8afa138c19f84de8af7000400580090026000c00680070022003c1b9837506ee0de417482f907060e14201840706f60df41c483cf002a04b401c8131045a08c411982350472090409e813f04be0504131814504ce05240a6826f02b605840b3816f050e05e40c08189032206640fe8135026e0ee42bf824b055206ac15f81bd036a15ec15b81ad04aa093c155841d0812066c0c9818b030605ec1478289048605c4140840b02d209ec11f8163047a057424382710aee053c1358237078e10442b78505044e033c07480e5020a03240818551089e15aa2bfc001001600240098003001a001c008800f06e60dd41bb837905d20be41c18403080a101c1bd837d07120f3c00a812d007204c41168231046608d411c8241027a04fc12f814104c605141338149029a09bc0ad816103fa04d409b83b908fe12242388465080215dc12a8251047a075413d82cd02e2071c14482bf02f606f40c181b5031606b40c981a5033606740d181950356063415b8185049e05f4148841d08120a2c12181730506102c13e823f02c60574138814f04d608dc1e384110ade141411380cf01d2039408280c902061544227856a8afb000400580090026000c006800700220dcc1ba837706f20e0c1c28405080e0dec1be8389079e04b40988217045a08c411982350472090409e813f04be0504131814504ce05240a6826f02b6058409c8305065609342be824b08fe12242388465080215dc12a8251047a075413d82cd02e2071c14482bf02f606f40c181b503160ac40c981a3033515f6000800b00060034003801106e60dd41bb8379070610141bd837d07120f3c1168231046608d411c8241027a04fc12f814104c605141338149029a09bc0ad816102ce05bc1438179030206240c8819905520ac40da81bd0afa15c42b9825103920afc16081bf036e06bc2bc457d8002002c004801300060034003801106e60dd41bb837907061014203837b06fa0e241e7822d046208cc11a8239048204f409f825f0282098c0a2826702920534137815b02c200fc0fd81dd03ae120c240847d04aa094411e82cf04f607240b882c1051206fc0bd81b703060acc0c582ab0336064a2b7c001001600240098003001a001c008800f06e60dd41bb837905d20be41c183850806103c1bd837d07120f3c00a812d006e04c41168231046608d411c8241027a04fc12f814104c605141338149029a09bc0ad816103fa04d409b83b903aa0b342b7824b0912100411e827b04fa05c40b1828902ba05ec14882710306090c0a7818b04d6064c11b819b075e068c0d581b3056e06ec12782bd083a102c20882c50a0a094c05480e9024610b405d81050256027c080811f0ab214b411283e50aa915be000800b0026000c00680070022003c1b9837506ee0de417482f90706100c1bd837d07120f3c00a812d026208b41188233046a08e4120813d027e097c0a08263028a099c0a4814d04de056c0b0816702de0a1c0bc8181031206440cc81fd026a04dc1dc82a9055606ac0cd81b3056e064c0dd824f03160af42b7840903060b14169817b051e094c144824302e20a0421a816904f608fc0b18275047a12540ae845908aa095c138834b029e08ec13583b3046e0ed4282851b015202ec04a457b8002002c004801300060034003801106e60dd41bb837907060e14201837b06fa0e241e7822d046208cc11a8239048204f409f825f0282098c0a2826702920534137815b02c2059c0b7828702f206040c48191033211c421d824b049e0aa415b81aa8af300240098003001a001c0088385080e071c16382530aea092c24484710aee09540ea82cc8aeb000400580090026000c006800700220dcc1ba837706f20e0c201840706f60df41c483cf045a08c411982350472090409e813f04be0504131814504ce05240a6826f02b60584156819d032a06340c2817d051615d42bb81d5059a0954237843b047a093c13d82b902e206b414482ab02f6066c0c18193031515de0048013007e07ec0ed82db05be0964228825a8aeb000400580090026000c006837306ea0ddc1c1837b06fa0e241168231046608d411c813d027e097c0a08263028a099c0a4814d04de056c0b08487094e08f411f828304f515ce0048013000e0044203803f03f607740eb81cf059e075412a81db05b6123416f825908a2096a2b8c001001600240098003001a001c008837306ea0ddc1bc8383070a100c203837b06fa0e241e7822d046208cc11a8239048204f409f825f0282098c0a2826702920534137815b02c200fc0fd848b08ca118c21e8415049608f412a824f04f605c4144817b0306062c0c9819b055606b415c81bf0382071c16681d503b60b6c16f825908a2096a2b7c0070022100c20382bd057e07140de82cb056e095421d824e8adb000400580090026000c006838706f60df423f847d0a01) (q (ReplayFast.packedGroup 2 0xc00680070022003c1b9837506ee0de417482f907060e142018405080e103c1bd837d07120f3c0968131045a08c411982350472090409e813f04be0504131814504ce05240a6826f02b6058401f813703f607740eb857f049615c4241848108fa1294251856d04aa094411e808d01f20b3c13d80bb020a) (ReplayFast.packedGroup 0 0x400580090026)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x20000000100002000000040001200008100000080000000010600400080020220 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000100002000000040001200008100000080000000010600400080020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xb7412d835d0b09160e000800b000a0de417082eb05da0f3c0978131042e090409c82b305620aac2bb858703360b1c0ea819303b6062c0ef818303c205ec25a828906560a04129849d047d15c6000800b0012004c001800d000e0044002800f06e60dd41bb837905c20ba417c82eb07060e141c382ed080a0dec1be8389079e005409780330262085c1168231046608d4120813d027e097c0a08263028a099c0a4814d02a605640af803f03fa04d409b813903f60ee416d81d5039e07242b8858306ba1614126857503a60b640ef81e103c612d425c832b05fa08841b185870562068c0cd81930316060c0bd828902e21624125846508021174128823d058209e413d81bf02de0a040b082730ae60a1c11f815b047605e4147815507660604121814f03120a541358191048a08dc15183e5078e092428183ff0152152405d809a8b13000400580090026000c00680070022003c1b9837506ee0de417482f907061014203837b06fa0e241e78015025e04c41168231046608d4120813d027e097c0a08263028a099c0a4814d02a605640af816502da0a140bb817f030e063c0cb81fd026a04dc1dc82a705520abc0cc82a10366064412481bb03120fdc0c08179051a0a1c121816f04fe059c13c823f02c209cc11e815b04761164237846308aa055428d825504a2053c04a82cd05820af413580bb058a06fc11b80a904a615cc1e384310a09161e0038011080610142038577038e0b3412a843b087a093c12882b9058206fa2bbc1c1037e15da2c2c001000a0b8417582ed025e04c410b8139060a0d9425a84ed00aa0174028458380020024001800d000e004400282e105d60e141768405080e04bc0988217007e04e4274825b009e0b7c02e82d900aa074c25a8575060a09322b8c001001600240098003001a001c008800506e60dd41bb837905c20bac1c1838505da1014203837b06fa0e241e7812f0262085c1168231046608d4120813d027e097c0a08263028a099c0a4814d02a605640af8139090a122c24484870afe13a4128824b047a071c02782c104f201740df816f00aa15dc14384b502f20c140c0824d03120ac40c882a9033115ee0048013000600340028385025e04c410b813908a211ec1ac857b0ae209342ba81d303b20b742be825b0912092a2b8c001000a0b8417582ed025e04c410b8135026e04e41d483ab060a0d5425a84eb00ce01bc031457b8002001417082eb05da04bc0988217027207840fb84b507b215ba2b6c0010012004c001800d000a003c17082eb070a0bb40978131042e04e42b6838f0af612d402a806703c20174037857100c611442b78355049a15d40e981d905ba15f412d8489049515ee0048013000600341c2812f0262085c09a813702720ea41d583d9060a09342ba81d303b215ec125858108a211ec27581f70af91606000800b0012004c001800d06e60dd41bb837907060dec1be8389079e08b41188233046a090409e813f04be0504131814504ce05240a6815302b2057c2c081c7038206fc2bb82b1055206640c88189030205e4143816f04f208f423e848704b215e416c45818012004c0038011080e15fc2bc81db05b2075412c82cd090609522bfc0090026001c0088407007e07ec246848f04aa096416682db03a915f6000800b0012004c001800d000e00441b9837506ee0de41c18405080e0dec1be8389079e08b41188233046a090409e813f04be0504131814504ce05240a6815302b2057c0ef82dd03b6096c0ea848d0916121c0e7825504a208f40e482cd04f20b040e3816f037e15dc14382b102f20aa40c08199032206222bdc009002604bc0988135026e0ea41d5847f091215e416c825908a213ac12d81f705b915e600282eb05da00fc0ef82df03ce096c1ae8367098915d6000800b0012004c001800d000e00441b9837506ee0de41c18385080a101c1bd837d07120f3c1168231046608d4120813d027e097c0a08263028a099c0a4814d02a605640af81cd038e07040df8575047a09e40b7828702f206040c481910332068415781b3037615dc15882a9049611c4232825504a20b2c0e282bc8aef001c0088403080a06d415c81bd049e0afc20a82508aeb000400580090026000c006800700220dcc1ba837706f20e0c1c28405080e0dec1be8389079e08b41188233046a090409e813f04be0504131814504ce05240a6815302b2057c0b2816d050a05dc0bf8187031e065c237846308020954128824b05960a9c0e282af057a06ec0d945738002002c001800d000e0044007837306ea0ddc1bc82e907060e14201837b06fa0e241e7812f026208b41188233046a090409e813f04be0504131814504ce04dc1d78409046e093c13582b9029e0ac40aa81a302b6066c0b0819302ce062c0b78183050e05ec0bc8289030205c40c4827b032208f40cc84010552092a2b8c009000600340038011000a0bac1c282ed080a101c022804f09d20d741b384c48adf0024009812f026204d409b83a9075611ec275456d800200240098003001a001c008800505c20bac1c282ed080a101c0978131042e04d409b813907520e941d5856d00ba011402784c306ce13a423d8359097e017c03f806f0112019c04384b507b213aa2b6c001000a0b8417582ed025e04c410b8135026e04e41d483a500aa015c25a83db097d) (q (ReplayFast.packedGroup 5 0xdcc1ba837706f20be41c18385080e0dec1be8389079e005400e812f0262085c1168231046608d4120813d027e097c0a08263028a099c0a4814d02a605640af803f03fa04d409b813903f60ee40ee81d7040a0bcc1808303049a15d40e981d90b0211441ac857d0496117c24484710802117412d8255047a0b7c16e82cf04f2076c0fb81c902de07542b78587050e0d4c1588179034606040cd818903260a6c0c5824703060fcc147824307fa0fd427e8543019a0394062457d8002002c004801300060034003801106e60dd41bb837905f20e0c207837b06fa0e241e78015025e00c40988217045a08c41198235048204f409f825f0282098c0a28267029205340a9815902be05940b6828502ee05fc0c3803f03fa04d409b8139077215f40fb856f043e0d4c2bf825b05be076c0ea81cf0392161c15882a90332064414c8189048e06041f98179051a0a1c121816f07fa0fd413c84fd047a029c066846f08c602ec072809d018a153c22185448aff000400580090026000c006800700220dcc1ba837706f20be41c18387080a101c1bd837d07120f3c00a812f026208b41188233046a090409e813f04be0504131814504ce05240a6815302b2057c01f81fd026a04dc0fd83b903ba075c246848b0912121c12a82510a0208f4167808d04f2072405d816f0582029c14381bf02f206dc0c082b303120aac0cd81930536062c123818307e60a3c27e83fd04851606000800b0012004c001800d06e60dd41bb837907060e141bd837d07120f3c1168231046608d4120813d027e097c0a08263028a099c0a4814d02a605640af85810912121c2bf824b047a071c13c857702de0ac414382a902f206640c08191031116060048013000600340038385007e1604125847f04b20b640ef82df0af207e412d8323068613b22c0c007007e160419183430b06077c16f81f909da096a2c1c001001600240098003001a0dcc1ba837706f20e0c1bd837d07120f3c1168231046608d4120813d027e097c0a08263028a099c0a4814d02a605640af81db05b2075412c81cf08fa072411e858704f20ac40b782a9050e06640bc8191031206022b8c001001600240098003001a001c008800506e60dd41bb837905c20bac1c1838505da1014203837b06fa0e241e7801f025e04c410b822d046208cc11a8241027a04fc12f814104c605141338149029a054c0ac815f007e04e40fd81dd03ae15b418a83230686081c2bd857104b2123c241848108fe11f412a8251049608f41678279039205bc1608287037e05e40db8181031206440cc82a9035606cc0dd82bd038a0b2c0e981d90b06093418284b503c2) (ReplayFast.packedGroup 2 0x40058003000a0dd417082e905d60bb400d812f0262085c09a813702720ee42be856d0ae20c5417f82030af6093418284b500aa01d403e805d00f202240208073010a12dc264834f09b115ee001857d0af615c417882ff0aea16040e9457d8002002c0048013000600340038011000a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x20000000100002000000040001201008100000080000000010600800081020260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000100002000000040001201008100000080000000010600800081020260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x9440dd82cb057606cc15a82c30356093c12981a3083a10240cd81930316060c0bd828f0512090c0b88281081610b421a827b047e05840ad8155029e09ac11b83990a0e02a40678109024602ec07281190256024406180c9021e047c29c85510a5a0e5421f83d107a613e4248850c8afb00040058003001a003c1b9837506ee0de41748383070a0e1c1bd837d07120f3c00a812d026208b41188233046a090409e813f04be0504131814504ce07f409a81370772092c28082ab011a066c05d81930152062c0c1817b051205c413d816102b605540a7826b046e0ebc1cc85028b0700040058003001a003c1b9837506ee0de41748383070e0dec1be8389079e00540968131045a08c41198235048204f409f825f0282098c0a28267029205340a9815902be07f409a8137077208f42808279011a05bc05d8287015205e40c08189032206642c1816102b605540a7826b046e0ebc1cc85028b03000400580090026000c00680070022003c1bc82f9070a0e1c207837b06fa0e241e782410b02161c0b7828702f206040c48191033215f42458489090e12bc125823d0a020ab42bc808d01f2067414480bb020a06540bd80b701de06340c1854f030a062c20e82910326090c0cd82ab035a15ec1638253085a10d42ac457d8002002c0098003001a003c1b9837506ee0ba41c18385070e0dec1be8389002a04b4098822d046208cc11a813d027e097c0a08263028a099c0a4814d02a605640fe8135026e0ee42c2824b0b060584139815b047605541db814f04d608dc1d78503015202ec046850108b211542be45878002002c0098003001a0dcc1ba837707060dec1be8389045a08c41198235027a04fc12f814104c605141338149029a054c0ac815f02ce09e411e845908aa15f22c2c001001600240098003001a001c008837306ea0ddc1bc8383080a0dec1be8389079e04b40988217045a08c41198235048204f409f825f0282098c0a28267029205340a9815902be00fc09a813702720ea41d5847f08ca100412c8251047a114413c825b02de0b7416f828703ee076c0bc84eb03aa0b4c0c08355059a062412681c7032215ec15f8199037a15d40d045818002002c004801300060034003801106e60dd41bb837907060e14202837b06fa0e241e7812d0262085c1168231046608d4120813d027e097c0a08263028a099c0a4814d02a6056401f8135026e04e41d483ab07660e341bf823b04e6059c0b7828702f206040c48191033206842c08583049611fc232840104b2094411e845104b60b7416f81f703b613ac0ea82d306aa0b3412681c70af60afc0de85748b070004005800900260de41e78241007e0aa4156819d032a06340c2817d0516160c2bd81c7058e0b3412981d503b60b7c12d845104b211f424e823d047e0a0c13d45838002002c004801306f20f3c0968131042e090409c81ad05620aac126819b0326062c0c1817b051205c413d823d08fa0964228835504b615cc0fb82dc8b03000400580090026000c006838706f60df42448487095e12b4280850f017a0394068457f8012004c0038011080a101c01f81fb03ba075c0e081c70afe095416682cf03aa07240ed82c105be0944240848b04b2114412d457f8012004c0038011080a00fc241848d087a096412884510582096c0e482df039e076c0ea457d8002002c001800d001e0dcc1ba837705d20e0c1bd837d071200540968131045a08c41198235027a04fc12f814104c605141338149029a054c0ac81fd026a04dc1dc816104e6056c11d8155076e146c0a7809504d602ec11b80a9075e140a2bdc0070022100c20281b5057206f412782bf082a09422bcc0010016004c001800d001e0dcc1ba837705d20e0c1c3837b06fa0e2400a812d026208b41188233046a04f409f825f0282098c0a28267029205340a9815903fa04d409b83b902e20a0413d823f02c209cc0ad823b02aa0f341db814f04d608dc1d78503015202ec04680950a02115428d45778002002c1bc82f9079e005412081fd0aee09ec0b8828902f60a440c182430316102c21a81930a5e0a9405782490176026c2a445778002002c001800d000e00441b9837506ee0ba41c1840f06f60df41c48015025a04c41168231046608d409e813f04be0504131814504ce05240a6815302b207f409a813707720584139815b047605541db814f04d608dc2198505015202ec04a809b0142147c2a4855c8aeb00040058003001a001c008800f06e60dd41bb837905d20be41c1840306f60df41c483cf002a04b4098822d046208cc11a8241027a04fc12f814104c605141338149029a054c0ac81fd026a04dc1dc82b1055e068c0d982b7033606ec1278193057a1074204818b058a060c129817b051e0a2412181710502102c21a827b047e0584139849502b6095c0aa834b029e08ec13583cd07660edc11b85050152033c05d80e5012a032428d84410aa115ce0048013025a04c409a813707520eac23d84ea8ae3000400580090026000c006837306ea0ddc1c1837b06fa0e241168231046608d409e813f04be0504131814504ce05240a6815302b2057c16682cb058a074c12982d904b211f424e823d047e0a0413c456f800e0044202840703820b040e38251059a10f412a456d8012004c0038011080a101c238846504aa094416581c50579) (ReplayFast.packedGroup 6 0x96c16e82df03ee076c2b981d5049a0b3415781c7036615ec0dd82b1057a0aa40e2819905960644169858103120d2c0c0825702f21254143827f047d1616000800b0012004c1bc83cf025a04c410b8241007e04e40fd857f037e0b6c16c81d505be0b3412d81c708a215ec0d682ab0336064c0c5818302f60a242bc8585050e05e40c081890322066415482b1049a0c0c18285708af300040058003001a0dcc1ba837706f20e0c1bd837d07120f3c1168231046608d4120813d027e097c0a08263028a099c0a4814d02a605640af816502da0a140bb817f0ade0d841b2824d056215e4154842f033209140c882928b0f00040058003001a0dcc1ba837706f20e0c1bd837d07120f3c0968131045a08c41198235048204f409f825f0282098c0a28267029205340a9815902be059409a81d305a20b2c0e282bd037606cc0d582a9033206440c4818102f20a1c0b7827f02ce08fc139849504ae0d2c11d83b30b0d15c6000800b0012004c1bc82f9079e0054096802f006204c410b824103fa04dc09c856f08a20d942c2828702f20a3c0c082430312102c216843503220a6c0cc82a9035606cc0dd82bd038a15c40ef81f109b6136410f8311043a091c29883f3088603642a280e501891616000800b000600341b9837506ee0ba41c1837b06fa0e2400a812d006e04c41168231046608d409e813f04be0504131814504ce05240a6815302b2057c0b281fd026a04dc1dc816f04fe059c11f8161092a056c0aa814f04d608dc1cc8503015202ec048850d0a260dfc112858706960d7c1b6825709da0b440fc81df05b115d6000800b0012004c001800d06e60dd41bb837907060e141bd837d07120f3c096802f006204c410b822d046208cc11a8241027a04fc12f814104c605141338149029a054c0ac815f02ca05b4142817702fe061c0c78197007e04d409b813903f60ee42bf81bf058e15ec0d6856d08ae11f4200845504960a9c0d481b103720aec16182cb03a607642ba825905b60b640ea81df05be0b340f8825b058a0af40dd81b303560abc154824d03320c0c18283650532136c26c821f0622087412383f3081a110c28c8545024a04ac09045758012004c01f845104b60b7416f81f703b615cc0ea824d059a0abc16281b3057a06ea2b6c001001600240098003001a00141b9837506ee0de41c1837b06fa0e241e7812d0262085c1168231046608d4120813d027e097c0a08263028a099c0a4814d02a605640af81390afe06fc2b7823d0b0615b413c845f08c211fc22e81d302de07641438179030206240c88199034215d412c83590b0915d6000800b000e0044007837905f2100c1e7812d005e04c410b8241007e04dc09c81fb0afe06fc2b782db03aa0b340e382bf0af606f40d681a50ada06740e982d3032a0b642ba818d03be0b7c126818503e2096c181830506ca05f426d84d905160c4410e817304fa15dc20e84090b16094c16282bd037606cc0d581a30336064c14d818b048e060c2c4840d08860a3c06281150486039408c80e3021a15ac22685508aef0004005800700220be4201840f07120f3c0968131026e093c2a782b7013a06ac05d81a30166066c0c9829b0316091c0c183f3051e150c1fa82428b1700040058003001a003c1b9837506ee0de417482f907060dec1be8389079e04b4098822d046208cc11a8241027a04fc12f814104c605141338135026e10242c5823704d6053c0aa815b02c209d413d817105060a2411f817b052212540c1824304ae062c1a58371069e064c11d82a507660f3412483f90aed162e17482f9002a04b409881fd026a04dc1dc83990866140c067812301ca04ac062811f0b12091c14e818b03060a3c121840b085a14c22c4c12d026204dc20684430a8d15be000800b000e0044002800f06e60ddc1708405025a00e40988217026a04dc09c83a9074a089c192832b067215bc02d806d00ba01bc021805f097e0e4c25e456f89c60cfc26f45838012004c001800d000e004400283850806101c09680390262085c01f813903f607740eb857f037e06dc125857d035a0acc2bd82b9049a071c1278303060a073421d81d304aa076416782cd03aa076c16d81df05be07c40f981f70ae60964247825b0b06089c1b583250672138a2b9c005025a04c410b813906b20d542b94583825a04c410b81390afe06fc0db81af0b06096c1ee836509b515fe01f81fb0afe0b6c0ea81cf039215ba2bcc001001600240098003001a001c008800f06e60dd41bb837905f20e0c1c28403080a101c1bd837d07120f3c1168231046608d4120813d027e097c0a08263028a099c0a4814d02a605640af816502da0a140bb817f030e063c0cb803f03f607740eb845908fa11bc231840104b20954128824b05b60b3c15381d503920abc2b782cd036606fc0e381bb0af60afc15e82b1037a0b1415482b704a606641278429086e06440c4829303020914146843907c6090c28884350122156405d80b68adb000400580090026000c006800700220014007837306ea0ddc1bc82e905f20e0c2018405080e0dec1be8389079e00540968131045a08c41198235048204f409f825f0282098c0a28267029205340a9815902be07f409a8137077208f413c816f050e05e40c08189032206640d081a9036206e42be845f08e2119422d856d04aa)) (q (ReplayFast.packedGroup 4 0x8b41188233046a090409e813f04be0504131814504ce05240a6815302b2057c0b2816d050a05dc0bf8187031e065c01f81fd026a04dc09c81fb077215fc0df856f0aea093c15c81ad0afa11bc231840108a609542a782510496027415380bb0352029c05782b503760af40e282cb03a607642b9825905b60b640ea81df05be0b340f8825b038e0b1415f8253037a15e415b81ab055e0aa4126819906060c140c8829909b613640c48311043a0604123828d07e6090c27d83f5085a0f4c29545738012004c01f845104b60b7416f81f703b615cc0ea824d059a0abc0e382b7057e06f22bec0090026001c0088405080e08f42be847108ca09542b682508b0f0024009847f08fa160c11e45758012004c0038011001e1014203812d026200fc09b81fb03ba075c2bf81bf0ade105421d840904a20954167857504a6161c11e85830ada11fc0d6857b038e0b340ea81db05b60b7c12c845104b5161e000800b0012004c001800d000a0dcc1ba837706f20e0c1c2837b06fa0e241e7812d0262085c1168231046608d4120813d027e097c0a08263028a099c0a4814d02a605640af816502da0a140bb817f030e063c0cb803f026a04e42bf81bf036e06bc2b7845908fa1004229824b054e06a40d881b90576070c164858703b2161412c845106b2) (ReplayFast.packedGroup 3 0x70022003c2018407007e07ec0ee81d70afe06fc2b785870852094c2ba81ad0af60ae4163824f059e10ec12a45758002002c001800d001e0dcc1ba837706f20ba41c1838506f60df41c483cf045a08c41198235048204f409f825f0282098c0a282670b0e0f241d1823f046e09ac0a7815502b605840b38281051205ec0c1818b0326066c0d282ab033a092c0ca8401031a08f40c2827b02fa0a2c14145878012004c2c385750912121c2c1823c8aeb000400580090026000c006800700220dcc1ba837706f20be41c1838508061014203840f06f60df41c483cf002a04b40178131042e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x20000000100002000000080001200008100000080000000010600400081020220 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000100002000000080001200008100000080000000010600400081020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x98c0a28267029205340a9815902be05940b6828502ee05fc0c3818f032e092c15381a90362163c0dc81c30575163e000800b0012004c001800d000e0044007837306ea0ddc1bc82e905f20e0c201840706f60df41c483cf002a082c099822d046208cc11a8241027a04fc12f814104c605141338149029a054c0ac815f02ca05b4142817702fe07f409a8137077215e42b6825b05ba07640e981cd038e0afc0de858f050e05bc13f816704f208fc0b0823d0792056c237856f02aa09540cc814f05920b2c0c8826b05a207140c48293046e095c15e8181048a0ebc1cc81bb051a140c15a82430246093c2058411088a0f94095811f0a65163e0038011001e0be42018015041604cc0fe813702f20a3c0c0824303120a540c8824503320f9415481ab03660adc0dd824f0ae21074204840b05a6095c227844d0a5a154406c80e5019115b6000800b0012004c001800d000e0044007837306ea0ddc1748383081e0dec1be8389079e00541058133045a08c41198235027a04fc12f814104c605141338149029a054c0ac815f03fa04d409b83b9091a121c2b6823d011a03e413c827b017604141408161015203bc11f815b0a9e0f240aa8409029e09ac11b83990a0516360da858d037a071c15f458d800e00442018407039e0b340e48255058210ec0df82b9049d162e0048013000e0044203847f08e215dc12a81d505991626000800b0012004c001800d000e0044007837306ea0ddc1bc82e905f20e0c1c28403080e0dec1be8389079e00541058133027608b41188233046a090409e813f04be0504131814504ce05240a6815302b2057c0fe8215026a04dc1dc81a30552066c125819308be11fc24484710802116c0c5857704aa08f40c181d5059a09e40bd828f038e0a2412182bf02e20a040de827b047e0adc0b082730792093c0ad823b083a10242058155076e14dc0a780c304d6039411b80cf0a05161e000800b000600340038011000a0dcc1bc82e105d60e141768405041600a409d821506120c4c25a805500ba012402584d1042613322c2c001001600240098003001a001c008800506e60de417082eb070a0bb42018405080e082c09d82150902122c232843d082a11a42bb824b04aa093c0ea82a9059a071c0e081bf05720ac41268309062612d402a805d0092012c26684d08aff00040058013000600341b9837506ee0e0c1bd837d071208b41188233046a04f409f825f0282098c0a28267029205340a9815902be05bc13c823d08b211542bf4583800e004400782f90806082c09d821503560ac40d982b7049a06ec1278331057a107416282530852160c05d80990b0a091414b8183051e090c21a840b0ab214dc07080e5018516161f185408b070044105813b042a02c405b8537082615622c0c2ab0552066c0d582b1032606cc126829503760cc412282bd08720b14129457f8002002c001800d001e0dcc1ba837705d20e0c1bd837d071200541058133045a08c41198235027a04fc12f814104c605141338149029a054c0ac815f02ca07f409a8137077205bc13f8167047e058413983c902b608ec0aa83b3076e053c28d826b012a08dc05d83af0152140a2bec2f9002a07f41f28435081615642968101020a03b22bdc001001600240098003001a001c008800f06e60dd41bb837905d20be41c1840306f60df41c483cf045a08c41198235048204f409f825f0282098c0a282670af6120c21d8577049e075415b81cf037a072415f82c1058e06fc15c81ad05620aac126819b0662064c129818b085210dc2ac818302f60a3c144824302e210c413d823702c209ac0ad8155029d15ee000800b0026001c008800f06f20be4203840f07120f3c120803f03f607740eb82550a9e1584167847903920b040df81b7035e0ab40ce8195031a06142bd819303360aac0d682b3036a09340de8331057e0b1c129849d0852156411f84350502090c14882888af7000c00682f9070e005401981fd03160a540c18245051e0f8c12183e5081614fc295822107fe15322bcc001001600240098003001a001c008837306ea0ddc1bc82f907060e1c201840706f60df41c483cf045a08c41198235048204f409f825f0282098c0a28267029205340a9815902be11b4240848b08c610f420a8469047a140412a824f04f202f40b780e5050e036c0bc81810aee075416681c7038206fc15c81ad0556066c0c9818b052a060c122828f07c614f41f282428aef0024009803f03f6076c16d82df04b2114412d45758002002c0048013000600341b9837506ee0e0c1bd837d0712082c099822d046208cc11a813d027e097c0a08263028a099c0a4814d02a6056409a81370772121c25884ad0ada08f405e827b01ca09cc069823b07660edc28f45738012004c001800d000e00441c28405080e068c0d581b3037615cc0e981d905ba096c246848b09120954128824b059a0aac0e381ad057e06f40da45738012004c001800d000e00441c28403080a07340e381c1037e15c41288465082a092c12782ab057206b22b8c0070022100c20382bf057a06f40e282b70596093c21d82548adf00240098003001a001c0088385080a101c243846f08c6100412d825504a2092c16e82a903b206ac0e981b3059606ec0e282bc8adb000400580090026000c006838706f60df424484870a01) (ReplayFast.packedGroup 6 0x68415482af049606cc2c581bb038e0af42b882c503a6094c0ec859503c207b40f984b509c20c0418f84ce8b0f00ac2c1832104320c0c2c345858002002c004801300060034003801106e60dd41bb837907060e14201840706f60df41c483cf005608b41188233046a090409e813f04be0504131814504ce05240a6815302b2057c2c1832104321204245846508c610f420a8577049608f412a824f03aa09e4166816f038e0a1c0e08179037e060415c818903220664154858505620c0c12645838002002c004801300060034003801106e60dd41bb837907060e142018405080e0dec1be8389079e08b41188233046a090409e813f04be0504131814504ce05240a6815302b2057c2c182510902122c2328463087a10542bb824b047a095412781d50af209e4166816f038e0a1c0e08573037e064c15c819b035a0aaa2c1c0090026000c006800700220e14203803f03f607740eb85830496164c2bc858f02f206040c4819103320aa40d581b303760af42c0819303360aac0d6856f036a16340de81d505aa0afc0ed81df05be07e42ba857704b6120c1ae836704aa0b3c0e482c7058206fc0db82b3049a0cc41b2825309da12841b882568aeb000400580090026001c0088379080e0f3c1058133048200fc09a81fb03ba075c2468255059e072416382c1037e06dc0d782b3055a09340ce8331032a094c0c684ab094e061412b823f02fa0d2c14582830ae91606000800b06f20be41e7824103160a540c1824502f60a3c144824302e215b42bd857703aa16340d682b1049a0c0c2c0457b8002002c0048013000600340038011001e0dcc1ba837705d20e0c1c38403081e0dec1be8389079e082c099822d046208cc11a813d027e097c0a08263028a099c09b848308fa1294251823d0a0209ec04680f902c202ec082815b016a03bc0aa854f029e1024205826b0aa2104411b45818002002c0048013000600340038011000a0dcc1ba837705c20bac1c1838705da100c203837b06fa0e241168231046608d409e813f04be0504131814504ce05240a6815302b2057c2bb81d5039e16040e682cd03a609540ec859508de10ec0f0823d0a02093c25a8279011a02f407c811d056e0cc405d80e5020a04ac0de80af016e036c06e80ef02520afc2bd82c70872094a2c0c001000e0044002800f05c20bac1768403038e0b1415f8571037a074c15b81d9049e10742ca81e1096a0cc42c08253085215f22cac0090026077c16e82d904b6114412c458f8002002c0048013000600340038011001e0dcc1ba837706f20ba417c8383080e103c1bd837d07120f3c00a801d041604cc1168231046608d4120813d027e097c0a08263028a099c0a4814d02a605640af816502da0a140bb817f03fa04d409b83b902ea0a1c0b8856d02de09fc2bf816704f208fc1a582f502c208f41e483cb02b6116423e846f08a605542bb8255029e0754135858d059a08dc0d683af07320aac281819b015203a4091819301760414095818b0122027407f811f0306153c29382050b1e0604146824308161044298852d088a0f9412b824505a60a4c1658191038a066415e82a9037606cc0d5458f8002001417082eb05da00dc0c48295032209140cc83e30552145415882250b02093425a805503c201742c7805106da0d9427645938002002c0048013000600340038011001e0dcc1ba837706f20ba417c83830806103c1bd837d07120f3c00a820b005a04cc1168231046608d4120813d027e097c0a08263028a099c0a4814d02a605640af816502da0a140fe8135026e0ee410d856f0556066c0c98573050e05bc13f816704f208fc0b0823d07920f2c0ad847d090e11bc231845302aa053c1358237075e0e6428180a9019e03a405d80e5020a027405f80c90206153c20e850b07d21644121828d03020a54122842f0ad6113c22585508b23001c0088403041604cc09b842d082215ac22785508ae705e42b981808adf00040048013000e004400282e105d60bb4203803f03f607740eb81ad0b1a07540ed81df03c212d4181824d056606dc0df82c103920b3c12a8483091a15da2b9c2f903160a540c18245051e0fc412145838002002c0048013000600341b9837506ee0de417c838306f60df41c483cf005a08b41188233046a090409e813f04be0504131814504ce05240a6815302b2057c22f846108fe122423884650802116c2c58577047a071c0ea8279057e16340b781bd035a0a1c0d28179033a06040ca8583043615cc0cd819303160a540c18245051e0fc412145738002001417082eb05da068c0d582b1036609340dd83030ae212d40e981e10ae5160e000800b000600340038011001e0dcc1ba837706f20ba417c8383081e0dec1be8389079e00541058133027608b41188233046a090409e813f04be0504131814504ce07f410a8135026e0ee42c1818302f60a3c144824302e20a0413d823f02c20f240ad8155029e09ac11b83af0732140c05480cf0176039404e80c30a9e107420585368b07000400282e105d60bb40c58297032609140cd81a303560ac40d9824d03760c0c15e8571058a074c2b981e1096a160c198843904a515ce004801303be15cc16c845104b1163e000800b000600341b9837506ee0de41c1838506f60df41c483cf045a08c41198235048204f409f825f0282)) (q (ReplayFast.packedGroup 5 0x161c126857b091a122412a824b059e072416081bf036e0acc155819b0326062c0c1817b051205c42b6457b8002002c0048013000600340038011001e0dcc1ba837706f20ba417c8383070a100c202840706f60df41c483cf002a082c099822d046208cc11a8241027a04fc12f814104c605141338149029a054c0ac815f02ca05b4142817702fe061c0c7819703fa04d409b83b90b0a09442c3824d0af615bc2bb81d50b1a0ac40d1819b0326062c0c1817b0512160c143816f04fe15fc0b38279047e0d2c0b0823d0792056c237840102aa0954125814f059a0a9c154826b038e0abc0cc8237057e06cc0c883af073206f40dd81890a060adc2b88181019e093c169828d01ca107412b82430192113c226840b0aa1160e000800b000600340038011000a003c1b9837506ee0bac1c1838505da10141bd837d0712082c099822d046208cc11a813d027e097c0a08263028a099c0a4814d02a605640af81350b060c842c282510b0e09342bd8179030206240c8819903420aa4157824b03661624200858b03760d2c17a8315047a071c15e82790ae20b1414081d305a608fc0ec859504ae079c0f984950982094c1c7832d09c515ee000800b0012004c001800d000e00441b9837506ee0de417c8383070a1014203837b06fa0e241e7822d046208cc11a8241027a04fc12f814104c605141338149029a054c0ac815f007e07ec0ee81d70b0a09442c3824d090611fc23e8255049608f41678279039205bc1608287037e06dc15982ab0336064c0c5818302f60a3c144824302e215ea2b7c001001600240098003001a001c008837306ea0ddc1bc82f907060e14202837b06fa0e241e7802d045a08c41198235048204f409f825f0282098c0a28267029205340a9815902be1614128821b0ade15e423f847d049608f41558279033605bc0c982870316060c0bd828f0512090c0b8857a8af3000400580090026000c00680070022003c1b9837506ee0de417482f907060e142018405080e0dec1be8389079e00541058133045a08c41198235048204f409f825f0282098c0a28267029205340a9815902be05940b6828502ee05fc0c3818f032e07f409a8137077216141288587049a15dc0ea858d0562068c0cd81930316060c2bc828702de09fc0b38279047e058411e83c902b611bc200815504aa092c0a782cd054e0aa413581c7055e066411b82bf03220ebc1cc81bd0312140c15b8181019e03a4127828d01ca041420e82430192040c1f685908af30004001800d000e004400282e105f20bac1c282ed080a00ac2c18321043216141288587049a05e414781810486062421681910332) (ReplayFast.packedGroup 1 0x400580090026000c006800700220de41c28405080e0f3c120803f03f607740eb858504a2)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x20000000100002000000080001201008100000080000000010600800080020220 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000100002000000080001201008100000080000000010600800080020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xb340e38571057e06b40de81a5033a06540c681850af208f42bf827908c2117422d816f050e05e40c0858504a60b0c16282cb057a074c0dd81d90ae606cc0f681f103ee06ac2ba81a304b2066c16c819305be062c14a825b03060d94147858704360c2c18384f7048a090c05283e107ca02ec04c853a8b0f003c1c083df002e161c26d84f709e20f5c1f781ff048a0da42684585866a16122bcc0010016004c00680070022003c2078389079e0f7c22b845908a615e407280bf018e142c204854e8af3035c07185270acd1616000800b0026000c0068005001e0dcc1ba837706f20e0c1bd837d07120f3c1c083df002e00ac1168231046608d4120813d027e097c0a08263028a099c0a4814d02a605640af823d04f205bc1438179030215fc230845d08b6161419e82190626161c27b84f107d60e5c0ff8579051205c413d816102b609bc11c832909c6016c040805d0112012c04284d107ae136a2c3c0010016000c006800700220014007837306ea0ddc1bc8383081e0dec1be8389079e0e041ef822d046208cc11a8241027a04fc12f814104c605141338149029a054c0ac80a5019603dc08380bb01ca041408c808f0126027405f80c101d2044c08b854f0ace15ac20483cb0a4e113c28583930a120f341e085170a320fcc2c38247053a062c0c1817b051205c413d816104e6056c11d815505de053c281826b046d161e000800b00060034003801106ea0de417182f7070a101c18884db00b201ac02e806f009a018426b84d5061e134a2c2c0010016001c008800f06f2103c1c483cf07020f7c01b82410b0a06ac0d1819b0326062c14a8183048a05ec1f783e1051213dc14080a50196041c11f80bb01ca04641e58099013a027c05f81130a82153c29382250aae1024211850a8b0b00040058003001a001c008800f06e60dd41bb83790706100c1bd837d07120f3c1c083df002e08b41188233046a090409e813f04be0504131814504ce05240a681b3056e06ec12782bd0812071416581d303b215cc0f281f30b0a13dc27883ef07d60e5c0ff82450af20a5c144818302e20a3c13d824302c20cdc0ad84e504de0cec11c45858002002c001800d000a003c1b9837506ee0de4170838306f60df41c483cf07020f7c1168231046608d4120813d027e097c0a08263028a099c05280cb01ee041c05d80e5020a04640478099017e03a408981170ace0f2c293850b072614241e084bf072e108c1938503046e09ac0a7815502b6058413d8171051205ec0c18297048a0fbc2a0457f8002002c0098003001a0e1c1bd837d0a02158408e812b025115f60038011080e160c157857d036609540dd82cd057a0b140e2857f04a515de000800b0012004c001800d001e0e1c1bd837d07020f7c23284630aee14041bf808d09e202ec052457f8002002c009800d000e004400783790806101c1e783df04820b040df857d04aa0b3416581c703a615c415f81d9056206f42b981a3056e07cc0cd824f032610240c5818302f60a240b8857f047a115c22c84530a1602fc07280d701c6149c2b3457f8002002c001800d000a003c1b9837506ee0de41c1837b06fa0e241e7838107be00d41168231046608d4120813d027e097c0a08263028a099c0a4814d02a605640af858304f209ec0b78161050e056c0bc815504de06040a7818904d606440cc857f065e0cf427184e5063a0ca41118237047214141cb80e909e2041407b457d8002002c0048013000600341b9837506ee0de41c1837b06fa0e241e7822d046208cc11a8241027a04fc12f814104c605141338149029a054c0ac815f08de15f411e819904f206440b78189050e06040bc45838002002c001800d06e60dd41bb837907060e141bd837d07120f3c1168231046608d4120813d027e097c0a08263028a099c0a4814d02a605640af816502da0a140bb817f030e063c0cb81a1054e066412581910802062411e818104f205e4143816e8b03000400580090026000c00680070022003c1c3840f06f60df41c483cf07020f7c235841d083613dc05280bb011a02742a7847108de14022bfc0070022101420382af0afe071c1668255087a15f412882c1037d15fe000800b0012004c001800d000e00440078379070a100c202840f079e0e041ef8037048215c415881a30552066c125819308c2119422d818b052a09440c18245057e05ec1f783e1037a0a2427b82b7050202940658107049e08fc05d80e5023210241e58099013e02fc08985410a16149c11284230aad15c60da8571037915f60048013000600340038011070a100c238843b0496093c15482b9056115ee0048013007e07ec0ed82db05be0964228825a8af305ec14881830486062c14b8337032609140cd833d062e068c27282b100b6093402e83130096133a2bbc001001600240098003001a0044007838706f60df41c083df08ca118c2338501011a02ec05380ab09f20ef41d6850a8aeb00240098005007e11441ac84eb04b60d5416f824d03b60abc0ea81b3059a06ec16282bc8adb001419c835904a615b416345738012004c0ef82dd05b2096c22882588ae3001c0088403080a070415f81bf04a20ae420a824e8adf0004005800f06f60e241c083df09e2142c1cb85088adb002400980070022101c01f81fb03ba075c0e782cf03aa095416d848304b1) (q (ReplayFast.packedGroup 5 0x116c29c840b082615642c2850b072615d22c2c0010016000c006800f06e60dd41bb837907060dec1be8389079e0e041168231046608d4120813d027e097c0a08263028a099c2c38135026e0ee41e583bd047e13e41408283071a0a2413d829102c2090c0ad82fb02aa140c0a7826b046d15d6000800b00060034007837306ea0ddc1bc838306f60df41c483cf07020f7c1168231046608d4120813d027e097c0a08263028a099c2c38135026e0ee428585090842108c293823f05020a0c144827b05220584121815b05f60554281814f04d608da2b7c001001600240098003001a001c0088005001e0e1c207837b06fa0e241e7838107be161c09a8137077212342458489090e140404680f9022202ec0828119014a029c05580ef021613c42a7837f083a102427c83bd0ade0e4c2854581800a003c2c38135026e0ee42bd85810aea075420b85770b09161e09981308b0b001c00884050b0606a40d881b904a20aec2c281c28aeb000400580090026000c0068011001e0e1c1bd837d07020f7c011802508ea11c423784730a02023405e80bb01ca029405680b901a603542788567072e0dfc1c583cb0a4e083c291820d0a391616000800b000e00440078407081e0e241e7838107be095416682c903a215fc09c857d025a04bc1cb84f1014a032c08380bb01ca046404e80bf0226045c2a7856708120f2c29383bf0a1515fe002803f0b060ce41ac83db07ba094c12c82c3058a0b5c16582bd03a606ec2b982d9036607c416f82af04b609341b284da8af3000400580090026000c0068007002200140078387081e0dec1be8389079e0e041ef8483090211fc23e84a30a02023407c81110176041408c80a5015603bc08584f10a9e0e5c0978131026e11dc204850b072615ba2c0c001001600240098003001a001c008800f070e103c1bd837d07120f3c1c083df0af607540e781c90b0204e42be812d025e04cc1cb8135026e13c41dc80a50196041c05d80e50232023404e80bf0226045c2b383cb0a4e11641df850108e211942a7841d0812142a2bec21702611606000800b0012004c001800d000e00440078387080a0dec1be838107be008c0128583035206c40dc82150b0204ec0988135026e0e9c1d483a507560ee42bb825105820aec0df857d049a15e423a847108de11cc280808d017a02ec07280a5015a02e406980d509e2159c1cb837f07160f2c293820f0a46083428e45798002002c0098003001a001c008800f06e60dd41bb83790706101c1bd837d07120f3c1c083df005a08b41188233046a090409e813f04be0504131814504ce05240a6815302b2057c01f858304aa) (ReplayFast.packedGroup 4 0xe14203837b06fa0e241e7822d046208cc11a8241027a04fc12f814104c605141338149029a054c0ac815f007e07ec0ee81d70af20f14212839b074208fc097857d027208f413c8281051205ec0c1818b0326066c0d181ab036606ec15e81c5039607442b78255059e0b2c0e481d3058207640df81b70af611fc12582ab035a0acc2b8824d038e15b416382cd04a6075419a81db03be0b7c0f9825b06d6138a2bdc005001e15e4212839b074204bc2be81390af615cc0ea81f3059a071c162857f0ae2094c158824d066a138c19f84de8adf000400580090026000c006800f070e0dec1be8579078a109424184710ace140405c80bb011915e6000800b0012004c001800d001e0e1c1bd837d07020f7c01c8587026a04dc1dc85790ade15ec2c081d5044e10ac21b84f70aee029406580f7020e046c05d80e5020a0464095808d011e027405f80c301ce03a408981270b0a11c423785008b0b00040058013001a001c008800f06f2101c2078389079e0f7c1208587026e09542a782cd0812071c2b881ad034a06740ca818d030a05f4145858508ae114c28545858002002c0098003001a0044002800f06e60dd41bb8383070e0dec1be838907be08b41188233046a04f409f825f0282098c0a28267029205340a9815902be08f4280827908be))) (q (ReplayFast.packedGroup 3 0x10941d0823f025e15f409c82bb038615bc2468489090e123c12a824b047a0b3c13c81c905020b0414481bf02f606dc0c1818b0326066c15581ad056615c412681c70ada0b340ea81db05b6077c12c81f706aa13aa2b7c001001600240098003001a001c008800f06e60dd41bb837907060e14203837b06fa0e241e7822d046208cc11a8241027a04fc12f814104c605141338149029a054c0ac815f02ca15e41e2823f04fe0a1c0bc8181031206440cc856f08fa11bc200825504960b2415481d1035606cc0dd82bd038a0b2c0e9857b03b115be000800b0012004c001800d000e0044002800f06e60dd41bb83790706) (q (ReplayFast.packedGroup 2 0x160c12884810916119423185670a0202e405d808c8b07000400580090026000c00680070022003c1b9837506ee0de41c18385080e0dec1be8389079e08b41188233046a090409e813f04be0504131814504ce05240a6815302b2057c01f81fb03ba075c2c181a9036206e42c38135026e0ea41d58579078a) (ReplayFast.packedGroup 0 0x400580090026000c00680070022003c1c3840506f60df42bc83c5084a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x20000000100002000000000011202008100000080000000010600000181010220 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000100002000000000011202008100000080000000010600000181010220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xafa2c4c0010006003400282e107060d6425f805f00fe01bc0448069010e12ec1aa84ea8b07000400580090026000c0068011001e0e1c1bd837d07020f7c2c1846b08ca118c2338501011a02ec05280a7015613c41bf84f9077a0eb428545838002002c009800d000e00440078405080e103c1c483cf07be00fc0fd81dd03ae09442c180a5019603dc083811b0176039408281190256022c046808f0126025c04c809d0142028c05f80c10186032407380e901ea044c08b81270ade15dc2a78255083a102416781c9058206fc0db81af034e067c2c4845708a6142a2c4c0010016004c001800d001e0dcc1ba837706f20e0c1bd837d07120f3c1c083df045a08c41198235048204f409f825f0282098c0a28267047a158422f846108ba116c2c3858909fa13fc1f983bd087e0ecc1fb838d0a16140c284823704d6053c0aa815b02c209ec0b8828902f6060c0c581930336068c0d581b303760af40e282cb03a607642c6859103d207b42c785690ad6149c211858a8b1f000c0038011001e0b9c17282f306020f7c016803d0456157c2c784130aea15cc29c84c7052e086c1f78347068a133c12245918012004c0ef82dd05b2096c22882588b1f00040058003001a001c008837506f20b8c17b8383070a0b9c1798407070212cc121805300ca01c403d829100ba01bc03c8089030a011c026806100ee020c0c684bb09920a7c263824706820c4426984d48b1b001c008840f007608a42ad458b8022003c1ef8039044e10ac2ac84130a711626000800b001e0dec1c483df005e08742c283cb0a1614241cb857c8b0f003c1ef840b07d614e22c2c0010016000c006837306ea0ddc1bc82e305ee0e0c1bd837d07120f3c1c0822d046208cc11a8241027a04fc12f814104c60514133823f0ad2124c2238505046e09ac0a7815502b6058413d8283051605f40c2818d032a0a7c2b9819d048e12cc0d28065056601bc12680610622135a2bec00100160044007837d07120f7c01c852708460f341e085170afa15ac113842b0ab2104c29c457d8002002c00380110806103c1e78381004e00ac2278493089214642a883fb07ce13bc1088529043215022c1c0010016004c00680070022003c207837b07120f3c1c083df09e213dc1cb837f083610ac1f58583014e033407380bb01ca0414046808f013a02fc07f81030ade15dc2a7856708120f2c293850b08b214222c1c00100160024009800d000e0044007840f07120f3c1c083df09fe13e41de83ad0b0611bc229850b015602fc07e80bb01ca041404e80cf01be03c42be854e8b07000400580070022003c207837b07120f3c1ef8571020a03a407780f101e615f42a7856f011a044405d81190156042c284850a8b03000400580090026000c00680070022003c1bc8385070e103c1bd837d07120f3c1c083df048211ec241848108fe11f425184770ada092c11e8501037e023407c8111036e02ec0828119035e029405580ef02160ab42a7819d081206540c6818502fa0a2c0b9827d02c605742bc850b09e20e5c284457f8002001417081c7058e0b3412981d50672076c25f81e503bd15f600580070022003c201840f07020f7c01a84f109ee0dfc1c5842b07ce13e4281843f0aa2124c11185528ae30004005800f06f60e241c083df01ee03ec07e84f109ee0e5c1bf841b0a1213e41d6850a8af7003c1e284250acd15de000800b0012004c001800d070e0dec1be8489090e14022bac001001600240098003001a001c008800f06e60dd41bb837907060e141c38405080e0dec1be8389079e0e041ef822d046208cc11a8241027a04fc12f814104c605141338149029a054c0ac803f03f607740eb84fd09fe0fcc1de83ad07660e341bf823b04e615d41258577020a03a4077857b047a140413d808d0ae202ec14580a5017205f427984f1030a10ac1e2818d0ace0654246848b033a095412882ad059e06bc0e481b7058206fa2bdc00100160024009800d000e00440078379080a101c2078389079e0e041ef8241007e07ec0ee81d708de118c229825504a2153c167841d03920b040df81b7035e069c0cf8573031a06140be828b02e605ac13b815d0af213c428580cb01ca02fa2bcc0010016000c006800f06e60dd41bb838306f60df41c4822d046208cc11a813d027e097c0a08263028a099c1cf83a1046e08e41358271029d15de000800b0012004c001800d001e0e1c1bd837d07020f7c07b80f9020613cc278850108560f1424385668aeb000400580090026000c00680070022003c1bc8405080e0f3c1c083df048200fc0fd81dd03ae11c4232840104aa094411e82cf04f6072416081bf036e06bc0d3819f0ae606340c2817d05160a0c2b8823f01d20f1408280f709e115ce000800305c60bdc1808195053e067412381a505660934183830d0622137426b806b00de01822b8c0010016000c006800f06e60dd41bb838306f60df41c48381045a08c41198235027a04fc12f814104c605141338173050609f411f8275078a056c2818155046e053c135456f8002002c0048013000600341c3837b06fa11c423785008adb0024009800700221014203803f03f607040e3856d04aa120c21e825904a20b6c16081d5039e07222b6c0090026001c0088405007e07ec0ee81d7059a0b3c0ea81c905b60b0412c848104a1) (q (ReplayFast.packedGroup 6 0x5340a9815902be09e413d828102c209cc144815b0ae205541f5814f09e609ac1bf838b046e0bbc28d823a8b0f0004005801300060034002800f06e60dd41bb837907060dec1be8389079e08b41188233046a090409e813f04be0504131814504ce05240a6815302b2057c11e856104f2117c22d82810b0e0a240bd81830316064c0cd81a3035606cc0dd82bd038a0b2c0e981d90b2207cc2b88185031a06540ce81a5035a0acc0da824d037a0afc163857f04a60e3c19a84e3067e137a2b8c0010016000c006837306ea0ddc1bc838306f60df41c483cf045a08c41198235048204f409f825f0282098c0a2826702fa0a44145824305060bec13d823702c209ac0ad8155029d15ce000800b0012004c001800d000a003c1b9837506ee0de41c1838506f60df41c483cf045a08c41198235048204f409f825f0282098c0a28267029205340a9815902be1224243824b047a0ab413c819d05020654144818d02f606140c1817d03160a2c0c98283033609ec1558161035a0acc0ad81b5049a05540de814f057e09ac0e382c70afe08dc1668253071e0c6c0ea833509be076c0f981de8aeb00040058003001a001c008800f06e60dd41bb837907061014203837b06fa0e241e7838107be08b41188233046a090409e813f04be0504131814504ce05240a6815302b2057c01f81fb03ba075c2ba82510ae6107421d840904aa0b3c0e482c1037e06dc0d781a7033e15c411e82790b2a0f2c1de823f05020a240bd81830316064c0cd81a3035606cc0dd82bd038a0b2c0e981d90b0a15dc04680bb014a029c278837f09f11616005800f07020f7c2c881ef0b0a13c427b837f085613e42b380e7020a040a2c2c00105c60bdc1c0802f01ee041c082811901ce03a408b84fd0ad2087422284470b0a0bec1218291030a06340ca829f033a091c0d284d705660c4412645958002002c0098003001a001c0088005001e0dcc1ba837706f20e0c1c382e505e60c041bd837d07120f3c1c083df005a00f41168231046608d4120813d027e097c0a08263028a099c01f85930aee140422f846108b6165405280cb01ee041c08d80bb01ca041408c812b0116023c04980970132028405f80c10186032407380f50226045c093850b0b0e0e4c284820b072e165c1d983f70a2e16342cc85270afa108c27e858b07e610fc2b5822b0abe112c209853904360fbc2cd8581046e0c8c1a1831904d6053c0aa815b02c209ec0b8828902f6060c0c581930336068c0d581b303760af40e282cb03a607642c881ed03ee07e426784ed048a096c14b82df053e0b64123825906b20d4c275459b8002002c001800d000a0dcc1ba837706f20e0c1bd837d07120f3c1168231046608d4120813d027e097c0a08263028a099c0a4814d02a6056417782fb0476090c139827b02e20a241488185031a06540ce81a5035a06d40de82bf058e15fc19382528b3300f42b38569092e08ac227855f07f614622cbc0010016001c008840f079e0e0401384ff0afa159c2b4858b089210e421084ef042214a22cac0010016001c0088005001e100c1bd838907020f7c27884f7072e0dfc21583e70b2a142c1c98509011e02ec05380b5017213fc2b58493093215422cac0070022100c1c080bf01fa039408280cd01c603c427f856b092612642a845718012004c006800f07020f7c22b8459090e114c28580bf01ca032c06b80e309ee149c21585668ae700040058009002600340038011001e100c2078389079e0e041ef824f0ae6115c22c848708de153c04e80bb014a02b405c84f70a4e10ac2b345738002002c001800d000e0044002800f06e60dd41bb8383081e0dec1be8389079e0e041ef822d046208cc11a813d027e097c0a08263028a099c0a4814d02a605640af823d04f215cc2c9856f0a9e027407780bb020a029405380ab0ae213c427b839306fe106c28583ad09f1164e000800b000a003c1bd838907020f7c04681110176046405280a70156042c27884f7072e0dfc20d84f9075a142c1c985088ae70004005800f06f20f3c1c083df04820f2c1de823f05020a240bd81830316064c0cd81a303560adc0de82bf038e15cc2b7808d0176029405384f106fe13e22b9c0010016002400980070022101c2078389079e00fc0fd82550a9e0b3407781d5020a076c16d80f905be09642bb845104b515d6000800b0012004c001800d0022003c1c3837b06fa0e041ef846b08ca118c2338501011a02ec05280a7015613c41bf84f9077a0eb4285458f8002002c0048013000600340038011001e0e1c207837b06fa0e241e7838107be04e42c1812d025e04cc1cb83a1026e13c405280cb020e046c05d80e5023204ac046809d014602fc0618113022e049c2b785770b1e153c23284630a01163e009800d000e004400783df0072107420a84090b1e159c2b482270856125c2ac841f0a16115c2b0845f08b614d22c7c00f07be0f2c29383bf0a151626000800b0012004c001800d070e0dec1be847f08fa14022c1c21702611606000800b000e0044002800f06f2100c2028407079e090401f81fb025a04c409a8137042e0e9c1d483ab077204e42c08583078a10941cd8579047e05740b1816905060a2c0be8185031a06540ce81a5035a06d40de85890ada09640df82db0572075412781cf082a10ec12882550afe) (ReplayFast.packedGroup 4 0x8cc11a8241027a04fc12f814104c60514133803f03f607740eb84150876094412a82cf03920b040df81b7035e15cc2bd80b901c6040c08b80bb01ca041408c80950146030c06480e701e6041c2c384590802115412582ad055206740d58195036606340dd8185057a05f40e2828b05960a0c0e9816903b216440b181ef03e605742ca82370af209ac0a7815502b605840b38281051205ec0c1818b0326066c15581ad056606d412681bd057e0b1c2bf8253071e0cd419d84e28b2b00040058003001a003c1b9837506ee0de41c1837b06fa0e241e7838107be08b41188233046a090409e813f04be0504131814504ce05240a6815302b20c6c177834905f616541d9837f047613cc13983eb02ce090c140829105111656000800b000600340038011001e0dcc1ba837706f20e0c201840f06f60df41c483cf07020f7c017822d046208cc11a8241027a04fc12f814104c605141338149029a054c0ac84f909fe0fcc21f821d0b2a0a24140816704e608ec28d85210716126c27983eb07ce154c2a8459580020b8c17b803f03f605ec14881830486062c222829d04ae091c16984d705b60d4c12c45718002002c001800d001e0dcc1ba837706f20e0c1bd837d07120f3c1c083df045a08c41198235048204f409f825f0282098c0a282670292))) (q (ReplayFast.packedGroup 3 0xa0c2b8851707620ecc27c458f8002002c0048013000600340038011000a003c1b9837506ee0de41c1840f06f60df41c483cf045a08c41198235048204f409f825f0282098c0a28267029205340a9815902be05942c78215027604c409a8137074e0ea41d283ab0aea0e7c1e2842507360e7420c823f04fe0a1c0bc8181031206440cc85730ade02ec05c857b091a122c2bb854f01f20414077456f8002002c0048013000600340038011070e103c1bd837d07120f3c046809d0ade153c23284630a0115ce000800b0026000c006800700220014007837306ea0ddc1bc8383070a1014203837b06fa0e241e7822d0462) (q (ReplayFast.packedGroup 2 0x9042c7847b091e120c240847f08fa16242b6824b047a023405e80f9037e02ec0728105036e029405380d301aa03ac0d782ad033a06540c6818502fa0a2c2c981390b0604bc1cb83a109e1164e000800b00060034007838705e60df41c48381042a04ec0988135026e0e9c23b8593073e0f141d0823f0a4a) (ReplayFast.packedGroup 1 0xb1e04cc098458f8b1e04d41dc81368b1f000400580090026000c006800f06f20e141e7838107be))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x20000000100002000000000011202008100000080000000010600000281010260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000100002000000000011202008100000080000000010600000281010260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0x6f40dd82b7057a093c0e2841d08120b2c1698581046e0e7c28580bf01ca033c07185788aff000400580090026000c00680070022003c1b9837506ee0de41c1838508061014203837b06fa0e241e783c3007608b41188233046a08fc120813d027e097c0a08263028a099c0a4814d02a605640af803f0afa04d409b83b9034606ac0d981bb0afe15d40ea81cf0aee07240e385710ada09540d682b1034a0aac126819d0496065422f846108ca100422e845b031a094411e8185057a0afc13c817d038a06f4140828b05960adc144828303a60b4c127817b052209ec0ec841d0812060c0b0818b02b6064c0aa82a5029e09ac2c082370ae60e7c2c2858304b20b640ef82df03f2096c1b2835d06ce13b41b8822906de095c124844b08920fdc2bd854b015202ec04d45838012004c228858304b607dc16e4585801e0e041ef83c30afa04d409b83b90272085c09783990a06033c07480e5020a030c08185350856159a2c1c0050afa04d409b83a907560d641aa84ea8b03001c0088403070215f409a813706920bec12b8243089e102c1f58445089a154429880c901ca03622bfc001001600240098003001a001c008800f06e60dd41bb837907060e141c38405080e103c1bd837d07120f3c1c083c3045a08c41198235047e090409e813f04be0504131814504ce05240a6815302b2057c01f81fb03ba075c2be8135026e12342458489090e0954128824b047a140416782ab04f2023407c81c9035a0a0405d8105058215b414480a9015e02e407781bf038e153c0db8577081206bc16a82ad033a06540c6818502fa0a44145828304f605840ad8155029e09ac2bc834905f6095c121840b07d6111422685308af3003c1c0857d026a04dc1dc8237073e15e4282457d826604c22bdc00f070210241dd85048af30f0c219844b0ac515de0038011080e073c16681c90ae209522bac009002600fc0fd81db05b60b7c12c845104b515ce000800b0012004c001800d000e0044007837306ea0ddc1bc8383070a100c202837b06fa0e241e7838107be0f0c1168231046608d411f8241027a04fc12f814104c605141338149029a15b40d681a505560674125819508fe1194200818d04a208f40c282bf02fa06f414582b70506093c13d840902c2056c0aa826f029e08e41358397074208dc1cc850301d2041407b810309ea10ac2b345718012004c001800d000e00441c28403080a11c421d843d0496093c12882ab058206b40df82b88adb06d42b681bc8adf002400980070022101c01f81fb03ba075c0e782cf03aa095416d848304b115b60038011080610140e082bf037e094415c8415049d) (ReplayFast.packedGroup 3 0xa2405480b901de06dc0bd854f035e060c20482ad031606740c98195033606341558185035a05f4148856d0516071c141857704f60b540b0858102b605540a7826b046e0e7c2828433089615922bfc001001600240098003001a001c008800f06e60dd41bb837907060e142018405080e0dec1be8389079e0f7c1e1822d046208cc11a823f048204f409f825f0282098c0a28267029205340a9815902be059413f828702f206040c48191033215f409b857f0336064c0c5818302f60a3c144828102ce09e40b0823d02b6115c243846f08c6100422981550aea0954128824b029e075416682a904d6071c0d582bf0366)) (q (ReplayFast.packedGroup 2 0x44007837306ea0ddc1bc8383070a0e1c202840f06f60df41c483cf07020f0c1168231046608d411f8241027a04fc12f814104c605141338149029a054c0ac815f007e07ec0ee857d026a04dc1dc857f08f6123c241848108fe11f4251856f04a2092c11e8501039209e404680f905820a0405d8105037e) (ReplayFast.packedGroup 0 0x800b0012004c001800d000e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x20000000100002000000000021202008100000080000000010600000080010220 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000100002000000000021202008100000080000000010600000080010220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1d0409)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x20000000000000000000000000000000200000000 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000000000000000000000000000200000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x190401)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x2000000000000000000000000000000020000 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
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
  have b15 : plus l z d 15 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b128 : plus l z d 128 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b28 : plus l z d 28 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 28 = true ↔ (∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 27 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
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
      exact peel_all [17,145] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b8,b72]) rfl
    ·
      have b8 : plus l z d 8 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 7 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
      by_cases h_80 : (∃ i,(z i).2.val=15 ∧ (z i).1≠(z 0).1)
      ·
        have b80 : plus l z d 80 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 80 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 15 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_80)
        by_cases h_16 : (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1)
        ·
          have b16 : plus l z d 16 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 15 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_16)
          exact peel_all [33,161] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b16,b80]) rfl
        ·
          have b16 : plus l z d 16 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 15 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_16) (eq.mp a))
          exact peel_all [5,9,16,31,57,58,64,103,128,135,145,153,156,161,205,224,257] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b15,b28,b29,b32,b51,b64,b67,b72,b76,b78,b80,b102,b112,b128]) rfl
      ·
        have b80 : plus l z d 80 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 80 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 15 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_80) (eq.mp a))
        by_cases h_16 : (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1)
        ·
          have b16 : plus l z d 16 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 15 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_16)
          exact peel_all [5,6,9,16,24,31,33,57,58,64,103,128,135,145,153,156,160,205,224,257] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b16,b28,b29,b32,b51,b64,b67,b72,b76,b78,b80,b102,b112,b128]) rfl
        ·
          have b16 : plus l z d 16 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 15 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_16) (eq.mp a))
          exact peel_all [5,9,16,24,31,32,57,58,64,103,128,135,145,153,156,160,205,224,257] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12,b15,b16,b28,b29,b32,b51,b64,b67,b72,b76,b78,b80,b102,b112,b128]) rfl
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
      by_cases h_87 : (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1)
      ·
        have b87 : plus l z d 87 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 87 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 22 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_87)
        by_cases h_23 : (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1)
        ·
          have b23 : plus l z d 23 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 22 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_23)
          exact peel_all [5,9,17,31,47,57,58,64,103,128,135,144,153,156,175,205,224,257] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b15,b23,b28,b29,b32,b51,b64,b67,b72,b76,b78,b87,b102,b112,b128]) rfl
        ·
          have b23 : plus l z d 23 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 22 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_23) (eq.mp a))
          exact peel_all [5,9,17,24,31,46,57,58,64,103,128,135,153,156,175,205,224,257] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12,b15,b23,b28,b29,b32,b51,b64,b67,b76,b78,b87,b102,b112,b128]) rfl
      ·
        have b87 : plus l z d 87 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 87 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 22 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_87) (eq.mp a))
        by_cases h_23 : (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1)
        ·
          have b23 : plus l z d 23 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 22 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_23)
          exact peel_all [5,6,9,17,24,31,47,57,58,64,103,128,135,144,153,156,174,205,224,257] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b8,b12,b15,b23,b28,b29,b32,b51,b64,b67,b72,b76,b78,b87,b102,b112,b128]) rfl
        ·
          have b23 : plus l z d 23 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 22 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_23) (eq.mp a))
          exact peel_all [5,9,17,31,46,57,58,64,103,128,135,153,156,174,205,224,257] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b15,b23,b28,b29,b32,b51,b64,b67,b76,b78,b87,b102,b112,b128]) rfl
    ·
      have b8 : plus l z d 8 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 7 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
      exact peel_all [5,9,16,24,31,57,58,64,103,128,135,144,153,156,205,224,257] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12,b15,b28,b29,b32,b51,b64,b67,b72,b76,b78,b102,b112,b128]) rfl
