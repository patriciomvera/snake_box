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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (leaf 4440547) (.fork (leaf 4489617) (leaf 39729766433)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 466329117457) (leaf 85214231748627))) (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 56007327) (leaf 136902151184565))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 57842559) (leaf 130303738880045)) (.fork (leaf 141304224768221) (leaf 62129454243881)))) (.fork (.fork (leaf 52615184480) (.fork (leaf 131407143526599) (leaf 118209782161559))) (.fork (.fork (leaf 55597677) (leaf 1228109365533442170262822191216)) (.fork (leaf 97318524526761) (leaf 1129071441495734758279360872520))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826572574799) (.fork (leaf 16404059292234702979) (leaf 140200551768223))) (.fork (leaf 54516201) (.fork (leaf 132505178595529) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 65427854876711)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 10 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 4292977))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 141304358904001)) (.fork (leaf 87421576536091) (leaf 59930162339885)))) (.fork (.fork (leaf 141303956250857) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661))) (.fork (.fork (leaf 113811198713999) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 54225993848))))) :=
  ⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),⟨(incC true 2 4 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 11 (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 135804115935383) (.fork (leaf 55794309) (leaf 4407735))) (.fork (leaf 43219853397) (.fork (leaf 440421933773) (leaf 4489677)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 138005018599635) (leaf 472101184289))) (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065)) (.fork (leaf 4473219) (leaf 34636831121435))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538825) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 46732801187861) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307)))) (.fork (.fork (leaf 95119231787051) (.fork (leaf 58384713) (leaf 4440491))) (.fork (.fork (leaf 139105066770555) (leaf 124807926014083)) (.fork (leaf 130307766132963) (leaf 85222285795459))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 601) (leaf 911196409186092210184163819568))) (.fork (leaf 467537224469) (.fork (leaf 1163737994057491022557568614486) (leaf 460020114175)))) (.fork (.fork (leaf 673) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 89618989211651) (leaf 4506029)) (.fork (leaf 4538837) (leaf 1005271996146404660473263865878))))) :=
  ⟨⟨⟨(incC true 14 28 5 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 24 49 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455724622579) (.fork (leaf 25840603766799) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 42817151055) (leaf 53598585)) (.fork (leaf 1138971334737397541162416439372) (leaf 106113677910161)))) (.fork (.fork (leaf 470893077275) (.fork (leaf 132503030833321) (leaf 67626072629275))) (.fork (.fork (leaf 136903762026649) (leaf 107213323526147)) (.fork (leaf 102815008776219) (leaf 141304358510783))))) :=
  ⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 54696447) (leaf 132505178579145))) (.fork (leaf 4489723) (.fork (leaf 4374829) (leaf 119311307448517)))) (.fork (.fork (leaf 51809779796) (.fork (leaf 4588005) (leaf 55450203))) (.fork (.fork (leaf 42145980485) (leaf 435992208065)) (.fork (leaf 114912723574861) (leaf 57285435))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 141304224686273) (leaf 62125695672337))) (.fork (.fork (leaf 4456857) (leaf 56367819)) (.fork (leaf 106115691307167) (leaf 124801751244899)))) (.fork (.fork (leaf 54352341) (.fork (leaf 4587983) (leaf 62127843418129))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333)) (.fork (leaf 15976165094388424707) (leaf 128108608430249))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 9 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 43756789853) (leaf 4407775))) (.fork (leaf 94018647187587) (.fork (leaf 4571523) (leaf 52228882915343)))) (.fork (.fork (leaf 4538779) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4374827)) (.fork (leaf 58384741) (leaf 4571561))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel))⟩,⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067229307) (.fork (leaf 4571585) (leaf 49796268086))) (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 40132468775) (leaf 138003407790235)))) (.fork (.fork (leaf 112706183635021) (.fork (leaf 136905372803241) (leaf 136901614280873))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 44964896879)) (.fork (leaf 4588021) (leaf 4440533))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55614063) (.fork (leaf 42682916941) (leaf 31339772813353))) (.fork (leaf 53565813) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 1267728283084220674326203465856) (leaf 107211712913411))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096)) (.fork (leaf 16480603444543774819) (leaf 130307497500845))))) :=
  ⟨⟨⟨(monoC true 16 6 (by decide)),⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 5 2 (by decide)),⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 4374801) (leaf 4276601))) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)))) (.fork (.fork (leaf 51407077454) (.fork (leaf 4473317) (leaf 453979579121))) (.fork (.fork (leaf 42334217707533) (leaf 623)) (.fork (leaf 53205321) (leaf 1064685864255900868649226977326))))) :=
  ⟨⟨⟨(monoC true 21 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62125695672361) (.fork (leaf 4473321) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 461496689413) (leaf 106115691372719)) (.fork (leaf 42686259806) (leaf 444985893593)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 58203051) (leaf 141304358985951))) (.fork (.fork (leaf 457201197817) (leaf 4522423)) (.fork (leaf 647) (leaf 55528894341157))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587981) (.fork (leaf 136905641205941) (leaf 106113677861009))) (.fork (.fork (leaf 57662313) (leaf 575)) (.fork (leaf 4530727) (leaf 140203907735727)))) (.fork (.fork (leaf 4440475) (.fork (leaf 464852542219) (leaf 48051224604))) (.fork (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392)) (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),⟨(incC true 22 44 9 (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384725) (.fork (leaf 4555179) (leaf 140204578660475))) (.fork (leaf 95115071037453) (.fork (leaf 117111747322053) (leaf 61029808365639)))) (.fork (.fork (leaf 50601672770) (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415))) (.fork (.fork (leaf 4972718) (leaf 53008689)) (.fork (leaf 911196409186092210184164016208) (leaf 57105189))))) :=
  ⟨⟨⟨(endC h 41 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407767) (.fork (leaf 128107132035271) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 4325729)))) (.fork (.fork (leaf 45636067449) (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 124805644050563) (leaf 58022805)) (.fork (leaf 53823291506) (leaf 641))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 128106594902153) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (leaf 57613155) (.fork (leaf 22541129293829) (leaf 132503030833297)))) (.fork (.fork (leaf 4522497) (.fork (leaf 4432411) (leaf 4456905))) (.fork (.fork (leaf 120406926319643) (leaf 464449839883)) (.fork (leaf 129207986053219) (leaf 448207512287))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 27 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901619) (.fork (leaf 4588027) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 52212482138) (leaf 95117218521101)) (.fork (leaf 110511187435657) (leaf 437334549187)))) (.fork (.fork (leaf 121509793800269) (.fork (leaf 68727597867061) (leaf 141303956250817))) (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 4538777) (leaf 124801482776611))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132505178595533) (.fork (leaf 58399683) (leaf 747768376060085868192602570766))) (.fork (leaf 132506789388457) (.fork (leaf 655) (leaf 112711552868493)))) (.fork (.fork (leaf 53959077) (.fork (leaf 1030033819615609698666218127392) (leaf 473577759523))) (.fork (.fork (leaf 583) (leaf 101716972740661)) (.fork (leaf 56908557) (leaf 4424129))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48856629288) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 4497955)) (.fork (leaf 4424105) (leaf 58384761)))) (.fork (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4243835))) (.fork (.fork (leaf 4555201) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593))))) :=
  ⟨⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 105015105871919) (leaf 4432411))) (.fork (.fork (leaf 16079778123998781467) (leaf 101716973658265)) (.fork (leaf 871577492225609516479488393248) (leaf 665)))) (.fork (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 69827243729007))) (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 437603017411))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 28 56 10 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 57449295) (leaf 106114751783085))) (.fork (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656)) (.fork (leaf 69826572574767) (leaf 132507057627309)))) (.fork (.fork (leaf 56531679) (.fork (leaf 54532587) (leaf 114912858284177))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 72019286728707)) (.fork (leaf 103915460059181) (leaf 138004481663099))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 21 7 (by decide)),⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134705007239381) (.fork (leaf 940910596906454227163330347068) (leaf 55401045))) (.fork (leaf 24740152582149) (.fork (leaf 4522421) (leaf 615)))) (.fork (.fork (leaf 4309361) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (.fork (leaf 139100905971885) (leaf 124801482793059)) (.fork (leaf 5014110) (leaf 54303183))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 99517413531813))) (.fork (.fork (leaf 58186665) (leaf 141304358985975)) (.fork (leaf 4325759) (leaf 62129453998121)))) (.fork (.fork (leaf 54494462076) (.fork (leaf 4407703) (leaf 457066963705))) (.fork (.fork (leaf 4456887) (leaf 645)) (.fork (leaf 53778831) (leaf 4506061))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018599603) (.fork (leaf 57645927) (leaf 40134925950981))) (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 99509627953173)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 4587977) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 54876693)) (.fork (leaf 132505178546321) (leaf 137997233119347))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 8 (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 128104447402121) (.fork (leaf 58384717) (leaf 140204578857083))) (.fork (.fork (leaf 124808194449539) (leaf 134705812644067)) (.fork (leaf 98416693764227) (leaf 55253571)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 40669405231) (leaf 52822711))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 57088803)) (.fork (leaf 105015105675311) (leaf 66526426865737))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel)),⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(incC true 1 2 1 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 128106595147973) (.fork (leaf 67627146567723) (leaf 16408510665058967587))) (.fork (leaf 56171187) (.fork (leaf 138001394393243) (leaf 45501833335)))) (.fork (.fork (leaf 443509318355) (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361))) (.fork (.fork (leaf 4538785) (leaf 58006419)) (.fork (leaf 4555181) (leaf 127008023060679))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩,⟨(monoC true 19 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 8 16 4 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43432789811215) (.fork (leaf 1084509830362490931464203714614) (leaf 53332690018385))) (.fork (.fork (leaf 639) (leaf 114912455172233)) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 53332555767885) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 136904835801289) (leaf 16480616639220310139)) (.fork (leaf 120407194820635) (leaf 46843117578))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 448073278175) (.fork (leaf 114912724066449) (leaf 4407719))) (.fork (.fork (leaf 4522491) (leaf 51944013910)) (.fork (leaf 454248047345) (leaf 629)))) (.fork (.fork (leaf 822024830477183337389646970892) (.fork (leaf 4456879) (leaf 138004616012003))) (.fork (.fork (leaf 4473241) (leaf 461765157637)) (.fork (leaf 140200686117039) (leaf 124802288115811))))) :=
  ⟨⟨⟨(incC true 11 22 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 985462536780692576485103419406) (.fork (leaf 445254361817) (leaf 114912858317001))) (.fork (.fork (leaf 62128917192777) (leaf 58383297)) (.fork (leaf 105015105904687) (leaf 96214716899343)))) (.fork (.fork (leaf 85214231765019) (.fork (leaf 15971660945005240323) (leaf 55958169))) (.fork (.fork (leaf 101717107974313) (leaf 653)) (.fork (leaf 111610833232003) (leaf 53942691))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel)),⟨(incC true 9 19 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134705544077493) (.fork (leaf 103915996995637) (leaf 4596271))) (.fork (leaf 52231030431771) (.fork (leaf 4571547) (leaf 56892171)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 129207851311203) (leaf 55056939))) (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 4571537)) (.fork (leaf 103915996749877) (leaf 599)))) (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 96218475782191) (leaf 53332287332425))) (.fork (.fork (leaf 4210991) (leaf 85218258313243)) (.fork (leaf 132506789159081) (leaf 56138415))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136901614280857) (.fork (leaf 871577492225609516479488393296) (leaf 671))) (.fork (leaf 54122937) (.fork (leaf 1143928535577245169356555534414) (leaf 53331750412365)))) (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 4473301))) (.fork (.fork (leaf 118209782210711) (leaf 455590388467)) (.fork (leaf 1084509830362490931463398277174) (leaf 5218380))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 8 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53582199) (.fork (leaf 1138976170883411369896696709196) (leaf 106113677910169))) (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 67626341195803) (leaf 89620063739907)))) (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 69826438291503) (leaf 16476099295160590435))) (.fork (.fork (leaf 139104127393965) (leaf 87421577486363)) (.fork (leaf 463241732871) (leaf 125909315919971))))) :=
  ⟨⟨⟨(monoC true 5 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54680061) (.fork (leaf 4301323) (leaf 141303956300009))) (.fork (leaf 58384669) (.fork (leaf 4407803) (leaf 4268551)))) (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 1178595087991454503742496538716))) (.fork (.fork (leaf 435857973953) (leaf 4391281)) (.fork (leaf 122606218076311) (leaf 57269049))))) :=
  ⟨⟨⟨(monoC true 11 4 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 13 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 141304224751809) (leaf 119311441764553))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4506089)) (.fork (leaf 56351433) (leaf 106115691372703)))) (.fork (.fork (leaf 5218911) (.fork (leaf 113811198828687) (leaf 54335955))) (.fork (.fork (leaf 4506063) (leaf 62128917192781)) (.fork (leaf 476799378221) (leaf 141304358985919))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (.fork (leaf 440690401997) (leaf 136905641074869)) (.fork (leaf 472369652513) (leaf 38655893521)))) (.fork (.fork (leaf 4538755) (.fork (leaf 132507191861423) (leaf 4489627))) (.fork (.fork (leaf 127008828055651) (leaf 140204578398331)) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))))) :=
  ⟨⟨⟨(monoC true 17 8 (by decide)),⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 10 (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 452771472107) (leaf 4424117))) (.fork (.fork (leaf 69825498701855) (leaf 139103053717709)) (.fork (leaf 4227441) (leaf 467805692693)))) (.fork (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 66526963769417) (leaf 141304358969537))) (.fork (.fork (leaf 26941189365777) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),⟨(incC true 14 28 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 138001260044443))) (.fork (leaf 681) (.fork (leaf 96217938927759) (leaf 62128917192783)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 475322802985) (leaf 4235779))) (.fork (.fork (leaf 55777923) (leaf 66524279119913)) (.fork (leaf 54428711542787) (leaf 4424141))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(incC true 19 38 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),⟨(incC true 29 59 10 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 40133315338245) (leaf 68725987057741))) (.fork (.fork (leaf 4555265) (leaf 136903761928345)) (.fork (leaf 4440451) (leaf 4473289)))) (.fork (.fork (leaf 102814740209691) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (.fork (leaf 133606032564323) (leaf 132505178579089)) (.fork (leaf 137997098901611) (leaf 141303956185305))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304224768245) (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343))) (.fork (leaf 42414448713) (.fork (leaf 110512261177481) (leaf 53401953)))) (.fork (.fork (leaf 130305886822477) (.fork (leaf 66528306044981) (leaf 62129856897103))) (.fork (.fork (leaf 16512158879041675419) (leaf 138004481728683)) (.fork (leaf 4571545) (leaf 56498907))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140200551833775) (.fork (leaf 124802288148579) (leaf 133))) (.fork (.fork (leaf 131405532487823) (leaf 54483429)) (.fork (leaf 114912858316945) (leaf 62128917192721)))) (.fork (.fork (leaf 4522487) (.fork (leaf 478410187567) (leaf 57730333745223))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel)),⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57826173) (.fork (leaf 134702322573365) (leaf 134702322065461))) (.fork (leaf 466194883345) (.fork (leaf 4456897) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (.fork (leaf 4522489) (leaf 4456873)) (.fork (leaf 58384765) (leaf 470624609051))))) :=
  ⟨⟨⟨(monoC true 28 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 23 47 8 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318524526737) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 139104127590573)) (.fork (leaf 463107498759) (leaf 4260217)))) (.fork (.fork (leaf 58384657) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 24740957921293) (leaf 4555189))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 7 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 41743278143) (.fork (leaf 53188935) (leaf 4334095))) (.fork (.fork (leaf 57252663) (leaf 1064700371882249584611865968686)) (.fork (leaf 141304224751857) (leaf 120406925860891)))) (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 4456937) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569))))) :=
  ⟨⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456911) (.fork (leaf 62127843418185) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 141304358985967)) (.fork (leaf 54628696190) (leaf 132506789404873)))) (.fork (.fork (leaf 55810695) (.fork (leaf 4473271) (leaf 53332555800609))) (.fork (.fork (leaf 43354087511) (leaf 1183547452611514839356069363806)) (.fork (leaf 440556167885) (leaf 29140078338053))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 7 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538829) (.fork (leaf 472235418401) (leaf 4440499))) (.fork (leaf 38521659407) (.fork (leaf 99513654517813) (leaf 4505987)))) (.fork (.fork (leaf 4407707) (.fork (leaf 141300197744801) (leaf 133606166782051))) (.fork (.fork (leaf 54893079) (leaf 137997233119339)) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),⟨(incC true 27 55 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 65428391780451))) (.fork (.fork (leaf 50467438656) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 134702322327605)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 4972590) (leaf 53328528793617))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 467671458581)) (.fork (leaf 131404458745903) (leaf 141304358969585))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 26941189365801) (.fork (leaf 62129722662957) (leaf 16404006515675783203))) (.fork (leaf 48933703852041) (.fork (leaf 460154348287) (leaf 138001528610971)))) (.fork (.fork (leaf 679) (.fork (leaf 54155709) (leaf 62127843434569))) (.fork (.fork (leaf 4465183) (leaf 945862961526514563876414799934)) (.fork (leaf 66527500738633) (leaf 53689057392))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel)),⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 8 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455858856691) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012)) (.fork (leaf 68725987057749) (leaf 4407683)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (.fork (leaf 54712833) (leaf 137997233135739)) (.fork (leaf 95118829920301) (leaf 4555259))))) :=
  ⟨⟨⟨(incC true 16 32 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 4391293) (leaf 100615985504407))) (.fork (leaf 4440541) (.fork (leaf 92919001391241) (leaf 53385567)))) (.fork (.fork (leaf 53332555735117) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (.fork (leaf 124801482776643) (leaf 53331750363153)) (.fork (leaf 478275953455) (leaf 132506789388489))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 43891023967))) (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 57809787)) (.fork (leaf 39058595863) (leaf 140203773255855)))) (.fork (.fork (leaf 466060649233) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 1049828770395719859609753681960))))) :=
  ⟨⟨⟨(monoC true 18 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩,⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 23 47 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384753) (.fork (leaf 4407723) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 50064736314)) (.fork (leaf 85222151577731) (leaf 55237185)))) (.fork (.fork (leaf 40266702889) (.fork (leaf 911196409186092210183895384112) (leaf 57072417))) (.fork (.fork (leaf 66526963769429) (leaf 136904835670185)) (.fork (leaf 88520954912905) (leaf 56154801))))) :=
  ⟨⟨⟨(endC h 55 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 45099130993) (.fork (leaf 57990033) (leaf 4522453))) (.fork (.fork (leaf 127007486189767) (leaf 66528037642341)) (.fork (leaf 53286355050) (leaf 127008828350631)))) (.fork (.fork (leaf 55630449) (.fork (leaf 1084509830141125496230477217846) (leaf 66524279136309))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)) (.fork (leaf 97318390276241) (leaf 1267728283084220674327277469824))))) :=
  ⟨⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 16 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 107212249784323) (leaf 87421577420827))) (.fork (leaf 46574649350) (.fork (leaf 447939044063) (leaf 4325753)))) (.fork (.fork (leaf 4440571) (.fork (leaf 114912724066501) (leaf 4555237))) (.fork (.fork (leaf 454113813233) (leaf 42334217674757)) (.fork (leaf 130306155323469) (leaf 461630923525))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),⟨(incC true 11 22 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 985462537371051437238592258062) (leaf 445120127705))) (.fork (.fork (leaf 53331750395921) (leaf 58219437)) (.fork (leaf 105015105904783) (leaf 53332287348821)))) (.fork (.fork (leaf 4538775) (.fork (leaf 457335431929) (leaf 4571575))) (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel)),⟨(incC true 17 35 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 577) (.fork (leaf 4563499) (leaf 112706183602251))) (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 46734412161093)))) (.fork (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928)) (.fork (leaf 58384737) (leaf 97318390292525))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (.fork (leaf 65427854876743) (leaf 4440501)) (.fork (leaf 4260209) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 1208304440598833875863278780520) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 26940249612297) (leaf 106115557138605)) (.fork (leaf 69823216607263) (leaf 443777786579))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528440164409) (.fork (leaf 53331750412305) (leaf 124806046703747))) (.fork (leaf 58039191) (.fork (leaf 53762445) (leaf 4440525)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 99509896421429))) (.fork (.fork (leaf 4465183) (leaf 18144022454287)) (.fork (leaf 4506057) (leaf 120406926254107))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 29 11 (by decide)),⟨(monoC true 6 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 464584073995) (.fork (leaf 47380054034) (leaf 125909316690019))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)) (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 633) (leaf 110512261243017))) (.fork (.fork (leaf 437468783299) (leaf 112713163448397)) (.fork (leaf 66528305913909) (leaf 57432909))))) :=
  ⟨⟨⟨(incC true 22 44 7 (by decide +kernel)),⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 119311441666201) (leaf 51129505521691))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)) (.fork (leaf 16408563441617887363) (leaf 132507057823917)))) (.fork (.fork (leaf 56515293) (.fork (leaf 4407695) (leaf 54499815))) (.fork (.fork (leaf 7129) (leaf 105015105872015)) (.fork (leaf 136904835899561) (leaf 106115288703129))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 21 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 33538661785629) (leaf 53975463))) (.fork (.fork (leaf 473711993635) (leaf 103916265447477)) (.fork (leaf 138003542139035) (leaf 56924943)))) (.fork (.fork (leaf 4489665) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (leaf 4440547) (.fork (leaf 4489617) (leaf 39729766433)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 466329117457) (leaf 85214231748627))) (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 56007327) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 57842559) (leaf 130303738880045)) (.fork (leaf 141304224768221) (leaf 62129454243881)))) (.fork (.fork (leaf 52615184480) (.fork (leaf 131407143526599) (leaf 118209782161559))) (.fork (.fork (leaf 55597677) (leaf 1228109365533442170262822191216)) (.fork (leaf 97318524526761) (leaf 1129071441495734758279360872520)))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (.fork (leaf 16404059292234702979) (leaf 140200551768223))) (.fork (leaf 54516201) (.fork (leaf 132505178595529) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 65427854876711)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) (.fork (.fork (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 4292977))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 141304358904001)) (.fork (leaf 87421576536091) (leaf 59930162339885)))) (.fork (.fork (leaf 141303956250857) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661))) (.fork (.fork (leaf 113811198713999) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 54225993848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804115935383) (.fork (leaf 55794309) (leaf 4407735))) (.fork (leaf 43219853397) (.fork (leaf 440421933773) (leaf 4489677)))) (.fork (.fork (leaf 66528440279127) (.fork (leaf 138005018599635) (leaf 472101184289))) (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065)) (.fork (leaf 4473219) (leaf 34636831121435))))) (.fork (.fork (.fork (leaf 4538825) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 46732801187861) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307)))) (.fork (.fork (leaf 95119231787051) (.fork (leaf 58384713) (leaf 4440491))) (.fork (.fork (leaf 139105066770555) (leaf 124807926014083)) (.fork (leaf 130307766132963) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 452503003883) (.fork (leaf 601) (leaf 911196409186092210184163819568))) (.fork (leaf 467537224469) (.fork (leaf 1163737994057491022557568614486) (leaf 460020114175)))) (.fork (.fork (leaf 673) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 89618989211651) (leaf 4506029)) (.fork (leaf 4538837) (leaf 1005271996146404660473263865878))))) (.fork (.fork (.fork (leaf 455724622579) (.fork (leaf 25840603766799) (leaf 1084509830362490931464203583542))) (.fork (.fork (leaf 42817151055) (leaf 53598585)) (.fork (leaf 1138971334737397541162416439372) (leaf 106113677910161)))) (.fork (.fork (leaf 470893077275) (.fork (leaf 132503030833321) (leaf 67626072629275))) (.fork (.fork (leaf 136903762026649) (leaf 107213323526147)) (.fork (leaf 102815008776219) (leaf 141304358510783)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 54696447) (leaf 132505178579145))) (.fork (leaf 4489723) (.fork (leaf 4374829) (leaf 119311307448517)))) (.fork (.fork (leaf 51809779796) (.fork (leaf 4588005) (leaf 55450203))) (.fork (.fork (leaf 42145980485) (leaf 435992208065)) (.fork (leaf 114912723574861) (leaf 57285435))))) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 141304224686273) (leaf 62125695672337))) (.fork (.fork (leaf 4456857) (leaf 56367819)) (.fork (leaf 106115691307167) (leaf 124801751244899)))) (.fork (.fork (leaf 54352341) (.fork (leaf 4587983) (leaf 62127843418129))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333)) (.fork (leaf 15976165094388424707) (leaf 128108608430249)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 43756789853) (leaf 4407775))) (.fork (leaf 94018647187587) (.fork (leaf 4571523) (leaf 52228882915343)))) (.fork (.fork (leaf 4538779) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 4374827)) (.fork (leaf 58384741) (leaf 4571561))))) (.fork (.fork (.fork (leaf 139105067229307) (.fork (leaf 4571585) (leaf 49796268086))) (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 40132468775) (leaf 138003407790235)))) (.fork (.fork (leaf 112706183635021) (.fork (leaf 136905372803241) (leaf 136901614280873))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 44964896879)) (.fork (leaf 4588021) (leaf 4440533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55614063) (.fork (leaf 42682916941) (leaf 31339772813353))) (.fork (leaf 53565813) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 1267728283084220674326203465856) (leaf 107211712913411))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096)) (.fork (leaf 16480603444543774819) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 4374801) (leaf 4276601))) (.fork (.fork (leaf 1044890912811712427400822308902) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)))) (.fork (.fork (leaf 51407077454) (.fork (leaf 4473317) (leaf 453979579121))) (.fork (.fork (leaf 42334217707533) (leaf 623)) (.fork (leaf 53205321) (leaf 1064685864255900868649226977326)))))) (.fork (.fork (.fork (.fork (leaf 62125695672361) (.fork (leaf 4473321) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 461496689413) (leaf 106115691372719)) (.fork (leaf 42686259806) (leaf 444985893593)))) (.fork (.fork (leaf 100617059377319) (.fork (leaf 58203051) (leaf 141304358985951))) (.fork (.fork (leaf 457201197817) (leaf 4522423)) (.fork (leaf 647) (leaf 55528894341157))))) (.fork (.fork (.fork (leaf 4587981) (.fork (leaf 136905641205941) (leaf 106113677861009))) (.fork (.fork (leaf 57662313) (leaf 575)) (.fork (leaf 4530727) (leaf 140203907735727)))) (.fork (.fork (leaf 4440475) (.fork (leaf 464852542219) (leaf 48051224604))) (.fork (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392)) (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58384725) (.fork (leaf 4555179) (leaf 140204578660475))) (.fork (leaf 95115071037453) (.fork (leaf 117111747322053) (leaf 61029808365639)))) (.fork (.fork (leaf 50601672770) (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415))) (.fork (.fork (leaf 4972718) (leaf 53008689)) (.fork (leaf 911196409186092210184164016208) (leaf 57105189))))) (.fork (.fork (.fork (leaf 4407767) (.fork (leaf 128107132035271) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 4325729)))) (.fork (.fork (leaf 45636067449) (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 124805644050563) (leaf 58022805)) (.fork (leaf 53823291506) (leaf 641)))))) (.fork (.fork (.fork (.fork (leaf 128106594902153) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (leaf 57613155) (.fork (leaf 22541129293829) (leaf 132503030833297)))) (.fork (.fork (leaf 4522497) (.fork (leaf 4432411) (leaf 4456905))) (.fork (.fork (leaf 120406926319643) (leaf 464449839883)) (.fork (leaf 129207986053219) (leaf 448207512287))))) (.fork (.fork (.fork (leaf 137997098901619) (.fork (leaf 4588027) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 52212482138) (leaf 95117218521101)) (.fork (leaf 110511187435657) (leaf 437334549187)))) (.fork (.fork (leaf 121509793800269) (.fork (leaf 68727597867061) (leaf 141303956250817))) (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 4538777) (leaf 124801482776611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595533) (.fork (leaf 58399683) (leaf 747768376060085868192602570766))) (.fork (leaf 132506789388457) (.fork (leaf 655) (leaf 112711552868493)))) (.fork (.fork (leaf 53959077) (.fork (leaf 1030033819615609698666218127392) (leaf 473577759523))) (.fork (.fork (leaf 583) (leaf 101716972740661)) (.fork (leaf 56908557) (leaf 4424129))))) (.fork (.fork (.fork (leaf 48856629288) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 4497955)) (.fork (leaf 4424105) (leaf 58384761)))) (.fork (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4243835))) (.fork (.fork (leaf 4555201) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593)))))) (.fork (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 105015105871919) (leaf 4432411))) (.fork (.fork (leaf 16079778123998781467) (leaf 101716973658265)) (.fork (leaf 871577492225609516479488393248) (leaf 665)))) (.fork (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 69827243729007))) (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 437603017411))))) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 57449295) (leaf 106114751783085))) (.fork (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656)) (.fork (leaf 69826572574767) (leaf 132507057627309)))) (.fork (.fork (leaf 56531679) (.fork (leaf 54532587) (leaf 114912858284177))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 72019286728707)) (.fork (leaf 103915460059181) (leaf 138004481663099)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705007239381) (.fork (leaf 940910596906454227163330347068) (leaf 55401045))) (.fork (leaf 24740152582149) (.fork (leaf 4522421) (leaf 615)))) (.fork (.fork (leaf 4309361) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (.fork (leaf 139100905971885) (leaf 124801482793059)) (.fork (leaf 5014110) (leaf 54303183))))) (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 99517413531813))) (.fork (.fork (leaf 58186665) (leaf 141304358985975)) (.fork (leaf 4325759) (leaf 62129453998121)))) (.fork (.fork (leaf 54494462076) (.fork (leaf 4407703) (leaf 457066963705))) (.fork (.fork (leaf 4456887) (leaf 645)) (.fork (leaf 53778831) (leaf 4506061)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (.fork (leaf 57645927) (leaf 40134925950981))) (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 99509627953173)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 4587977) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 54876693)) (.fork (leaf 132505178546321) (leaf 137997233119347))))) (.fork (.fork (.fork (leaf 128104447402121) (.fork (leaf 58384717) (leaf 140204578857083))) (.fork (.fork (leaf 124808194449539) (leaf 134705812644067)) (.fork (leaf 98416693764227) (leaf 55253571)))) (.fork (.fork (leaf 53332690001951) (.fork (leaf 40669405231) (leaf 52822711))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 57088803)) (.fork (leaf 105015105675311) (leaf 66526426865737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128106595147973) (.fork (leaf 67627146567723) (leaf 16408510665058967587))) (.fork (leaf 56171187) (.fork (leaf 138001394393243) (leaf 45501833335)))) (.fork (.fork (leaf 443509318355) (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361))) (.fork (.fork (leaf 4538785) (leaf 58006419)) (.fork (leaf 4555181) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 43432789811215) (.fork (leaf 1084509830362490931464203714614) (leaf 53332690018385))) (.fork (.fork (leaf 639) (leaf 114912455172233)) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 53332555767885) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 136904835801289) (leaf 16480616639220310139)) (.fork (leaf 120407194820635) (leaf 46843117578)))))) (.fork (.fork (.fork (.fork (leaf 448073278175) (.fork (leaf 114912724066449) (leaf 4407719))) (.fork (.fork (leaf 4522491) (leaf 51944013910)) (.fork (leaf 454248047345) (leaf 629)))) (.fork (.fork (leaf 822024830477183337389646970892) (.fork (leaf 4456879) (leaf 138004616012003))) (.fork (.fork (leaf 4473241) (leaf 461765157637)) (.fork (leaf 140200686117039) (leaf 124802288115811))))) (.fork (.fork (.fork (leaf 985462536780692576485103419406) (.fork (leaf 445254361817) (leaf 114912858317001))) (.fork (.fork (leaf 62128917192777) (leaf 58383297)) (.fork (leaf 105015105904687) (leaf 96214716899343)))) (.fork (.fork (leaf 85214231765019) (.fork (leaf 15971660945005240323) (leaf 55958169))) (.fork (.fork (leaf 101717107974313) (leaf 653)) (.fork (leaf 111610833232003) (leaf 53942691)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134705544077493) (.fork (leaf 103915996995637) (leaf 4596271))) (.fork (leaf 52231030431771) (.fork (leaf 4571547) (leaf 56892171)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 129207851311203) (leaf 55056939))) (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954))))) (.fork (.fork (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 4571537)) (.fork (leaf 103915996749877) (leaf 599)))) (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 96218475782191) (leaf 53332287332425))) (.fork (.fork (leaf 4210991) (leaf 85218258313243)) (.fork (leaf 132506789159081) (leaf 56138415)))))) (.fork (.fork (.fork (.fork (leaf 136901614280857) (.fork (leaf 871577492225609516479488393296) (leaf 671))) (.fork (leaf 54122937) (.fork (leaf 1143928535577245169356555534414) (leaf 53331750412365)))) (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 4473301))) (.fork (.fork (leaf 118209782210711) (leaf 455590388467)) (.fork (leaf 1084509830362490931463398277174) (leaf 5218380))))) (.fork (.fork (.fork (leaf 53582199) (.fork (leaf 1138976170883411369896696709196) (leaf 106113677910169))) (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 67626341195803) (leaf 89620063739907)))) (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 69826438291503) (leaf 16476099295160590435))) (.fork (.fork (leaf 139104127393965) (leaf 87421577486363)) (.fork (leaf 463241732871) (leaf 125909315919971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54680061) (.fork (leaf 4301323) (leaf 141303956300009))) (.fork (leaf 58384669) (.fork (leaf 4407803) (leaf 4268551)))) (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 1178595087991454503742496538716))) (.fork (.fork (leaf 435857973953) (leaf 4391281)) (.fork (leaf 122606218076311) (leaf 57269049))))) (.fork (.fork (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 141304224751809) (leaf 119311441764553))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4506089)) (.fork (leaf 56351433) (leaf 106115691372703)))) (.fork (.fork (leaf 5218911) (.fork (leaf 113811198828687) (leaf 54335955))) (.fork (.fork (leaf 4506063) (leaf 62128917192781)) (.fork (leaf 476799378221) (leaf 141304358985919)))))) (.fork (.fork (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 85221614641283))) (.fork (.fork (leaf 440690401997) (leaf 136905641074869)) (.fork (leaf 472369652513) (leaf 38655893521)))) (.fork (.fork (leaf 4538755) (.fork (leaf 132507191861423) (leaf 4489627))) (.fork (.fork (leaf 127008828055651) (leaf 140204578398331)) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 452771472107) (leaf 4424117))) (.fork (.fork (leaf 69825498701855) (leaf 139103053717709)) (.fork (leaf 4227441) (leaf 467805692693)))) (.fork (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 66526963769417) (leaf 141304358969537))) (.fork (.fork (leaf 26941189365777) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 138001260044443))) (.fork (leaf 681) (.fork (leaf 96217938927759) (leaf 62128917192783)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 475322802985) (leaf 4235779))) (.fork (.fork (leaf 55777923) (leaf 66524279119913)) (.fork (leaf 54428711542787) (leaf 4424141))))) (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 40133315338245) (leaf 68725987057741))) (.fork (.fork (leaf 4555265) (leaf 136903761928345)) (.fork (leaf 4440451) (leaf 4473289)))) (.fork (.fork (leaf 102814740209691) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (.fork (leaf 133606032564323) (leaf 132505178579089)) (.fork (leaf 137997098901611) (leaf 141303956185305)))))) (.fork (.fork (.fork (.fork (leaf 141304224768245) (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343))) (.fork (leaf 42414448713) (.fork (leaf 110512261177481) (leaf 53401953)))) (.fork (.fork (leaf 130305886822477) (.fork (leaf 66528306044981) (leaf 62129856897103))) (.fork (.fork (leaf 16512158879041675419) (leaf 138004481728683)) (.fork (leaf 4571545) (leaf 56498907))))) (.fork (.fork (.fork (leaf 140200551833775) (.fork (leaf 124802288148579) (leaf 133))) (.fork (.fork (leaf 131405532487823) (leaf 54483429)) (.fork (leaf 114912858316945) (leaf 62128917192721)))) (.fork (.fork (leaf 4522487) (.fork (leaf 478410187567) (leaf 57730333745223))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57826173) (.fork (leaf 134702322573365) (leaf 134702322065461))) (.fork (leaf 466194883345) (.fork (leaf 4456897) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (.fork (leaf 4522489) (leaf 4456873)) (.fork (leaf 58384765) (leaf 470624609051))))) (.fork (.fork (.fork (leaf 97318524526737) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 139104127590573)) (.fork (leaf 463107498759) (leaf 4260217)))) (.fork (.fork (leaf 58384657) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 4440549) (leaf 55417431)) (.fork (leaf 24740957921293) (leaf 4555189)))))) (.fork (.fork (.fork (.fork (leaf 41743278143) (.fork (leaf 53188935) (leaf 4334095))) (.fork (.fork (leaf 57252663) (leaf 1064700371882249584611865968686)) (.fork (leaf 141304224751857) (leaf 120406925860891)))) (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 4456937) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569))))) (.fork (.fork (.fork (leaf 4456911) (.fork (leaf 62127843418185) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 141304358985967)) (.fork (leaf 54628696190) (leaf 132506789404873)))) (.fork (.fork (leaf 55810695) (.fork (leaf 4473271) (leaf 53332555800609))) (.fork (.fork (leaf 43354087511) (leaf 1183547452611514839356069363806)) (.fork (leaf 440556167885) (leaf 29140078338053))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538829) (.fork (leaf 472235418401) (leaf 4440499))) (.fork (leaf 38521659407) (.fork (leaf 99513654517813) (leaf 4505987)))) (.fork (.fork (leaf 4407707) (.fork (leaf 141300197744801) (leaf 133606166782051))) (.fork (.fork (leaf 54893079) (leaf 137997233119339)) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719))))) (.fork (.fork (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 65428391780451))) (.fork (.fork (leaf 50467438656) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 134702322327605)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 4972590) (leaf 53328528793617))) (.fork (.fork (leaf 911196409186092210184164016176) (leaf 467671458581)) (.fork (leaf 131404458745903) (leaf 141304358969585)))))) (.fork (.fork (.fork (.fork (leaf 26941189365801) (.fork (leaf 62129722662957) (leaf 16404006515675783203))) (.fork (leaf 48933703852041) (.fork (leaf 460154348287) (leaf 138001528610971)))) (.fork (.fork (leaf 679) (.fork (leaf 54155709) (leaf 62127843434569))) (.fork (.fork (leaf 4465183) (leaf 945862961526514563876414799934)) (.fork (leaf 66527500738633) (leaf 53689057392))))) (.fork (.fork (.fork (leaf 455858856691) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012)) (.fork (leaf 68725987057749) (leaf 4407683)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (.fork (leaf 54712833) (leaf 137997233135739)) (.fork (leaf 95118829920301) (leaf 4555259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 4391293) (leaf 100615985504407))) (.fork (leaf 4440541) (.fork (leaf 92919001391241) (leaf 53385567)))) (.fork (.fork (leaf 53332555735117) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (.fork (leaf 124801482776643) (leaf 53331750363153)) (.fork (leaf 478275953455) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 43891023967))) (.fork (.fork (leaf 1238016210762704572061983604852) (leaf 57809787)) (.fork (leaf 39058595863) (leaf 140203773255855)))) (.fork (.fork (leaf 466060649233) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 1049828770395719859609753681960)))))) (.fork (.fork (.fork (.fork (leaf 58384753) (.fork (leaf 4407723) (leaf 139105067032699))) (.fork (.fork (leaf 124807791796355) (leaf 50064736314)) (.fork (leaf 85222151577731) (leaf 55237185)))) (.fork (.fork (leaf 40266702889) (.fork (leaf 911196409186092210183895384112) (leaf 57072417))) (.fork (.fork (leaf 66526963769429) (leaf 136904835670185)) (.fork (leaf 88520954912905) (leaf 56154801))))) (.fork (.fork (.fork (leaf 45099130993) (.fork (leaf 57990033) (leaf 4522453))) (.fork (.fork (leaf 127007486189767) (leaf 66528037642341)) (.fork (leaf 53286355050) (leaf 127008828350631)))) (.fork (.fork (leaf 55630449) (.fork (leaf 1084509830141125496230477217846) (leaf 66524279136309))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)) (.fork (leaf 97318390276241) (leaf 1267728283084220674327277469824)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 107212249784323) (leaf 87421577420827))) (.fork (leaf 46574649350) (.fork (leaf 447939044063) (leaf 4325753)))) (.fork (.fork (leaf 4440571) (.fork (leaf 114912724066501) (leaf 4555237))) (.fork (.fork (leaf 454113813233) (leaf 42334217674757)) (.fork (leaf 130306155323469) (leaf 461630923525))))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 985462537371051437238592258062) (leaf 445120127705))) (.fork (.fork (leaf 53331750395921) (leaf 58219437)) (.fork (leaf 105015105904783) (leaf 53332287348821)))) (.fork (.fork (leaf 4538775) (.fork (leaf 457335431929) (leaf 4571575))) (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (leaf 577) (.fork (leaf 4563499) (leaf 112706183602251))) (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 46734412161093)))) (.fork (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928)) (.fork (leaf 58384737) (leaf 97318390292525))))) (.fork (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (.fork (leaf 65427854876743) (leaf 4440501)) (.fork (leaf 4260209) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 1208304440598833875863278780520) (leaf 1010224360840251973481320742936))) (.fork (.fork (leaf 26940249612297) (leaf 106115557138605)) (.fork (leaf 69823216607263) (leaf 443777786579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440164409) (.fork (leaf 53331750412305) (leaf 124806046703747))) (.fork (leaf 58039191) (.fork (leaf 53762445) (leaf 4440525)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 99509896421429))) (.fork (.fork (leaf 4465183) (leaf 18144022454287)) (.fork (leaf 4506057) (leaf 120406926254107))))) (.fork (.fork (.fork (leaf 464584073995) (.fork (leaf 47380054034) (leaf 125909316690019))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)) (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 633) (leaf 110512261243017))) (.fork (.fork (leaf 437468783299) (leaf 112713163448397)) (.fork (leaf 66528305913909) (leaf 57432909)))))) (.fork (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 119311441666201) (leaf 51129505521691))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)) (.fork (leaf 16408563441617887363) (leaf 132507057823917)))) (.fork (.fork (leaf 56515293) (.fork (leaf 4407695) (leaf 54499815))) (.fork (.fork (leaf 7129) (leaf 105015105872015)) (.fork (leaf 136904835899561) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 33538661785629) (leaf 53975463))) (.fork (.fork (leaf 473711993635) (leaf 103916265447477)) (.fork (leaf 138003542139035) (leaf 56924943)))) (.fork (.fork (leaf 4489665) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281878,120139825651606370488344,8151543455024211173045014564,35846809353279433902883828381193537086132278,64095750325580225478420028559423,3961659608259595000986059673665,64313627772494452406802274422850,14383355602767939,127596536630518583370,116292382422731106390091,8451416384296620163979120718,8448998237509485726276882513,8451416384296690532723298387,559878120757257931113495510918467699,147384471681,78929162243978103665840319288393709218534827495558,8212023098997335974059544719,3822993396831870252159535779984,36775956625,38386765970,38923702419,40534511764,43219194005,44830003350,45366939799,49125494936,51273240729,52884050074,53957922971,55568732316,56105668765,57179541662,57716478111,58253414560,59327287457,59864223906,62548906147,64159715492,64696651941,66307461286,66844397735,170744811688,64987767121915256146639552876713,1901354979499,1907260625068,127989809984170758318,15624128417435833,15575371702440122,1038482444534174224814269,8451416384314775299976958169,303476245283290184458277086,64095780548725715844149396213983,35966588746435604242022936243009519496564960,2414432684983263628590909325426887180690417430663400,1761687081193,120541450475,120540664045,122688147695,146312696048,170726461681,305741993610885359085577106872766697714,150605435123,4565774347430860575136832295157,123761889527,148996395256,145238757627,146312433916,86238722273439383881367815941645631050595296612613,147384996102,64095819234351943512282986811656,34482156471225555627140485267067148,114098213133,35846809353279433902883828381193537086132496,118260847290719539474,1200341533860421441271563722594016331220651531157606681,121467608145554379039,117432083801528930601,121503834853592469803,1344012992422486294958008871585589908982561201649193271,244597424051107799771622916636940865849,252573684006177816238196290913606439226,2463393257448241757790378160817389586702225442443592,8153984033592630577723019595,4482700129461215894136961126892461297997,89161234958923429303961611988374793111188594626900,8560440773122258826367439193,106551312390378294972762,150606221660,1840079802717,959924146214113622600290655,36206147532747944920301151966641484317430113,3644632100508856551023087980898,15324652449206633,1797660381548,1803565961581,15320253865824622,1031704150026294503215473,145237709173,1798198038903,1798735696253,311057201673539447808240220712296157567,150605697408,126769088193474859402,567164715057864448183450861143331213,1846523040142,1852427899280,121503641340619854225,1834710438290,306806014093868873628156406454549713856738529688,15478992077164955,1025495918658898573234591,15223485031092641,14682453367886243,1786386157988,14682447462109606,145239019943,281811021314183953288591506789509632424,121467801659600867753,15474204284391850,15421421283807659,148459786673,123125328636371276210,15131114779873718,69235813989854400959545846600120,126764729727234609593,38682501290526603175637321275183071092642239,4721985020816235739213540194724495856067,88066000847858773580431274631656733483131696583108,730416145139295392617681729139864373028979547398476229,70581075010332554258768285503945,1051739546661867618931149,567179788214572678761046820105851349,147386044886,3693336544184603096,148995609049,122688934362,123954087878666981853,15025548778312158,15175076990783967,576414167304315092601760240004043241,8536047980341835442569941486,148458738159,147386438128,69927305056287634861903425376754,311059716959742275538589418610991174132,14928779943711221,122296565148254540278,135573836280,84776730019711454914702035512877163176652828840441,127161046494980149755,1051739115552189626388988,40323728131240761338138923950674429,8398524109233535368553402878,8345329897430965788102201855]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1216160309867859298245913620443788118525661303769723821668240988854320974786008955568248798895025763663523600121040580090106252537176246583284565955147690958895252514662836664938813671779432511872786171894458677400078716164483578852936978755579783316153923786205944006570162220733534257573060783079507029957997986210781248579273545577873459374943553411642257948569634619285946609526008285542812007874505603374753263645424834045844755927293547488368587564086946757603814397904780001969626910793621324867263004267830205106929230876185565598304104522604407619131233646265830934748904719470014809792262013857917103820445920062973975662386938911764723982983898094547724878386927599951962665387745974748431126208841914234796808009285130716118742069473039275805189922843516707782392223223677519029314252594451049215530854980893743308363195198700811995900308189139123597067270625769781612760440529842667321362847877175941213004007672117268035308447448565497391858779539489249634115896457732762925363077072081023711136476151765786790950627245087774062350574536283048673853754453341079549202272794116612276439964049904177481560793699876026173359713749269053603749080525061161326788214117614206583996654537529246592083087223723820725922488591394681571288367205510301215488351630078088484624594935431774628243929564904122161141401219191778614149445481689709117966511790735091489977408636270245673647064315577296401037172655548848169653527056637820228550661254940256034048658718644995747596143027447815220330679848330657519082586498169190666498980541371233154651822910503635027003958475670046496753622686379084540944925528617718343068191109552216886859073916463392365887202912956799361631174930416732596807696260236810757889070243146663762099919673399045003922578682132369049197084225410450440531138306534451673242840114997394308040034229964615315292387572997043824933536900248541362327245476391288945410670327141954816009171605445753653430102690937512531304375399983726394805695971614414225969399431116738161244257305324769897153859499553438206563973342468539674476075055435171330503287903936855299973047887125304847586742558824388956067641460981621581339727382215686939676153312626088197824828943617138078761424764837091838851661351970976309126440837775485037295519878033909834589023648118909557001838963917790237734594747397614099515586156606777037617496320440410273752299802413823780473933034189840671880883457876450135186460493999376130651943062807162633511711919503206733459098701729010446776558854627061871518091896675365779448524383448712120637760666902488570102279467312937148014561456997330600326129976283464991187712732624544263068256860459972465651802695546048423871729830914722650196017573575221522618357714373887528115786006909216368490527411338261155771193359371982403522373979774724898337429447220943757148061124804283021027935581283104410821674147409150471146167314218118826825389083422189650210768185676326517761718535196349055225728122512052491843279966401466503674796922038165491461266896129191990077533644603411511044542483017283410516560088878840030897218403125715365912416668682827717974428135669943121134437947180342780790913774336370105486422901724597013991170547768084337360066849782317167603764414955182143971052403149024176000370252259759523738008555892391872584514586213850800403704099073701819992222957637337241772711428889253482645451312469425373640301965039256677009659085822962514739218605234882145690698043491370)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [295711850489736188775409259190474259060337250816,126372767029025149441,8371927150906203168004215298,297674348734314108021956894882429628322611827203,305740289611161949215212099532488086021,38682441475266792854423040603865357403099663,128386126751916298786,8451413137669663191098036773,45110495644783211040979675639321126,90989004122520579011121121537226811674958311461416,1041729071504341245628973,121503834854666342959,126764681347112178224,123918058929422537266,124314230557874655795,8451413137669733559842214453,244591987919667144500475095206665294395,121936281575574475324,150607008317,127161042247548441150,3367337155829698736964179202623,90989004122520579011160741663113041916900956967490,88066000728069408861265608118170708138271052141131,303082807363423605350829432214898610765,69235813985132034476676201386577,20402606677,8533844405090736984523903574,1870148244055,15122317612913240,70581075010332608579074835452510,20589403074207529472151292857833917951619998830137348703,15623750214062690,271179793743935201531046476141237637738,145237971564,120674974606304744046,69235813991036703948119510979187,4736615763168766612058005986942802563702,14730843690865272,297762730898501753850008625134205670010,69235815202176403069772645077628,69235818830280045900932190638719,303082401606292808860307489078749958797,2439314832576714665409562650273912344023695,15623756119839376,121900248380509000337,4179563652427549416711757435538,82949852973047826185738552011429001487106198213268,76006292801014731719675900597689718104484476097175,46710264473,148457951906,2047303558353575475705379100190985248477872,1038482426519775446143689,297762730957926503398663511738679300810,1798197318347,1785849221836,122296560900822831821,34400759437766595860423767918940939,37484250259842012524943799266415374,1845984662288,1038482372476579113145105,1845986104082,1857798705939,117432079554097222423,14808364562631199524194012085828302203164726043,271180036934751020713509114522490376990,244597423456874819511891398246761239327,1031694024579704590013218,11169720492843011442752615704951481882287906757872555518785742803761,36843219267795362675362925625846748806222657,294727840996886766499319826449681087925468631876,294727497991594592443221663943957535976337806150,285803329829581245551024742556783186760,532374232387833465962916436630410057,8451637450077511537241461581,14836409692427086,6099033274804232426413989097672820246152851457188593737523787642438270339617617,8207659807779973084289296443001086775107261269,5027157135411371524408303438998029057507668445562199610213,311059554541992192645243296406311113578,4575714142308980677426222142315,2504638410930206115896554092240310257161069,4833217762395335503453115126638,294727710328457868858949856513831834126475432817,64551381168808963453445864526710,95142064855619948178544925005492386080550140771654288623186581980812164,2463369707861312109452340699098893670032475127124869,2480175237227036855928376740146708434010930350756750,128386078372599272338,2480175237227042172840359879810200049239171472135068,8183255918123063861530694576,8156659550091542019687158705,302666563282271494281637393868691103772659782580,304629028859742189118092537076684159585186059190,305610261648477536536320108680680687491449197495,307572727225948231372775251888673743303975474105,2463370778297081638922251492813370757153827414184892,15276268031677373,36696154141114096307688411401343230541927367,8345251977951424170941322191,8318655609919902329097786320,8292059241888380487254250449,8238866505825336803567178707,14735224557114326,14227716433974231,283144549279841255679351079270186554328,4575714142308998702820921643993,9833197860365142662722582444608522269206364668666198791138,5358039045545741793034449818596,124314375698778887143,120541909993,559878120757249813249022404493906929,20320002274039748544318674498305230023273223509722108927]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 85994616246705606072980893429121701568482951461591959960052357780969540548078954932168251424663127229237038305103749203997385043782646497930415978006276984165139657800949877287055187342394833514024868401014269417127359063647769866846170872648203593747227463287979277341141458646462551375310654478531228694260377852530372300867118153563232064756304081807272728084778751043157678811873350073189583207229287517952305045128187351992169451266313213298441804486650300658349944390047735191465971097714381416576655716999881951655470741510581907100700238381336235678675104885137581470164504890793747569622639801380001848223713750237699886940219678620932576384680573196378188291839951331582159269053697611128183020619640409566349722241273326592027573103613870823349752760097036824355506103469804219976914547454560582680051836076764720990957447569653370293581004438989123852655237877572891999577938653254033498810629524461858629264660186329454940039539266208713983006200935137636997891691174803242558679047882592191806546846699517594980836469876114091469185219102906398473883932849975881152539335019881479573892747423239015463296151532056296049415159690459360594308302452582306192867494593201618227323814056305077724679858666948220638375754545412050295108936905033844776938007910426783024371285202262169519880244681928021018458351758028938491573497709973453267650172482056991095215560367768609209926992173900173393271884070706501149660875082282000740819507946144557212524712460232834868436230877387076281268408713128348029039302710365934917143887410116051644962214818980274634612798270347863115531904648422471209729890485862311461685675423969136821529945295310116448700206876426154097649989700842154546432023278991240840139670090310247258384524869119183089004023447105975343068632153858432011462544351032675883614996676942365685952163051721489929537511140777397970722196381083269248426347210685649162602492408019963038507101385431778995868819385835472273126407895988500596966982019106007391955050700924960072590867401406465975464644669128359830503595434590395756732555210568792414366064560949543053171120529702368179009937121116622481563801181855953812157174334537844393324952120133821024817277437394232257726490540409812440219814411324074416508996817062922061674226383250566750392486081615502242543445375062747641266838763824527503873927803397184861488536866329784236544946364410406530005007617630855804746080355243976735363394368373068760650470508087497462288955656600802619611656635722961704751456569621700350240868547869228475310550501860581552623461559668807029118747456087715426914473384641254489820620526898672035455071198367385589735219774011131959932417110643555947671835756781666550375221267295550890978271046332706757964822082019316478786839173147009491308483809418676996404971521837163131669094405059146128480249657581438909085219628221763040458702438173343128249845639243789341798528987783897586999708058856458515744883494459572389097097954351376961866655695474686221389067247801611175307101581715456986929252314882442232213994309950021259781038978976435966520122563098966164103071307589934364507418270370094747338889736984485827579893987099085249462736203684917685190906985608883928251814319279446277194876259699565755023513608851445543556967156159388986071777295848829773966951957956994562322653733171328908744950563714)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2480178047126387022481593868389608011879870638429184,4338039321449963725856814863361,3961699507091521129016755229700,4337971620718603565688125330437,274454940333379726998606860,37971137029051781328765050830296077,266528063735506930964549791254217921550,148459983887,123918058931033347089,303467979844908465599124502,69235813991036703948121926898711,8451637449356935600889205784,38682441475266792854423040459743572257477657,36347989608005851935649620457165850,4199311454362698736779508880411,29857420400348812579478538015904796,249909548939914125583305533325630411805,37970849813664483375029323816408095,37971156855437289494456716139041824,34400759437766595860423767918646305,244591987919674399236038446894653281314,36997363477330665144080504037938211,36997413008230420575052420924675108,38782482959815263049639250856088615,3961659608259324778411347678248,4912437462133768681051288769577,4516285764802221305012859180074,3307908780684086572792722691116,2693854246634682870958395888686,3644650234838908665829292250160,3248480404358026903089244673073,3644650234838872628229737813042,3644650234838908665822849799219,4120135278462438794664872514613,4516285765982939033117445461047,4516285765982939033117443494968,4516266421989107470946063881273,4516285765982939033116906624058,4516285765982812925730270483515,4635142516864261006841076126781,4991675297235325671585865274430,4338039321449963725853593113663,4338039320564501984921908876352,4338039321449963725856814339137,4833217762395335503453114078274,3961620920271913868842934473795,3961659608259595000986596676676,4575714140242945341170752361541,4575714142308998702820923479110,11107018054345552226680508951688139331301643337,10527187777519456040206032219439163946605876298,10883939814321707678706251463424657362205643851,146526066145070976717710275041220724235848904053836,10750244229500660261384961928487635270785045581,10125714474249002219938788087332641783094023246,1762224018513,1774036620370,1810011362387,1810548298836,1834173502549,1881960846422,1894310384727,5486784809631421341623958738008,44785719597174923942692205560665177,44461201043516497215909049540088922,44947978874004137306083783570953307,44785977091124784314196519618745436,43812421430149504133847051557016669,44786076203709068153779755927016542,45435113311025921607346067968169055,44461557650050641426996599906440288,4736716620114328340358944851130610750561,38803245693227757678421519636638503999542370,2918428407213271075427887035313955492238435,4736724327786593931330864671223300691044,350936555694264008684753275828303762533,146312959078,5397653126802873961831221793896,44217812128272677170821682524656746,44217990394058842542234905365320812,44218069622222537542325996582737006,44218049870799285927118155486925936,44218168734806821381909232891008114,7883151592712914041070687352,2836760639152245844196677129530331121489018,42269789607494636109080268566762620,138791064701,145236661374,145236923519,145237447808,145239282817,43893293574614250444038526504080515,150606681222,5556109451831402637018309694600,45515886342906384077954306606961802,144158790795,43567685481380364176538565123380365,147387094158,5437267208060006130627993769104,148459918481,148460835986,5476881289317138299424765744276,44867027501375695995801217406473366,148998493335,45029286778204909359192795416761497,45029366006368604359283886634177690,45029465118952888198867122942448796,140940973213,142014452894,547221897164575450549104420306556063,125539552712201344161,126332283006326477986,69235813992955435547764557419685,124314472455802131624,558093268712135992523297119877665962,127989809983096886443,8615846824533484254498002092,123125280256248845486,166441856444660025612658211763647387883485074058094554748081,36843219267795729181776880734129774940722357,20581011483265365810265073901266469769799111073356420279,554523564621892117937061686239761593,554523564621893003380777224298435771,37202557447264359055945085551459665806038208,124710789224084608195,125539504332078912709,4586521565243464228630873813984763253960,125539552713275217098,4601143073207005451210001295472451392717,4586521565253371375722615702271308928208,127125013299914675413,127989761602974454998,118296880485785015514,119053577583770801372,120710959421247788255,120711007801370219746,2446561502400708387606826364515379128699698555229412,120674974607915554022,120711007802981029096,164235002993937070758853244912199986183318574902133559235819,543652193074331871110774166021543149,36472992052585609469737219363277668569781489,3049092192575986951805936803254530428998899,2967424424514961720574726897470906058249462,2989202495997901782236382872346539223782649,3010980567480841843898038847222172389315836,3021869603222311874728866834659988972082431,34401264526975211570229864595395841,34401264526975211570229864594412803,34401264526975211516177872167638277,34400789154372610601545474997753095,32291636405231357677767748917237001,32291636424574613711617968346076427,34238985495088146722386423364818189,34238985495089327422093531833013518,38620203875945421084130078857467152,40729594281769365617581106337092882,32940752769725387986456499514873108,20203310429922295510724108389651742,220661827365028850651958753277446886688,3049097510705073143356518418895975847990562,38803229741518084215638617454737763683702052,2967429076082324593615180072895991424292135,362234994638955640049776236956856423722,356911753345538916631358250414921553197,29856826167367814509814035403674927,88065688626536958410237262300772928968253761656113,90989004122527890414204376580424069034048866063667,1312285672546467317063593985411088289895732,1132582020774673485057561870645615002916150,78929162227644550053635273042151728061809953346871,84776730019711454914702050021020106358311085151545,128285350109823019194969492106852177218,34400878286055439148925267734697283,9833179898875216803956658095132899612981051190829436900682,2447661063330048512720323292452462393105861654451532,19721992341941682805469672339437155862404489917459699026,4331965722258202627208587964369940354391,1048517491344462476842329,69909253375505328485190044751195,8533844406189608695457748317,271177440578341782070598846770808886623,69691375927705657841269740213601,1051738321682768973370729,8424816769656296485252339051,2528407556556816421721069184797808806231793400386925,8478009210553279853588747632,567164715056655078543100153860986227,64551342483182735785312273929588,121467608145554380149,4601143073207005451210001302069521159542,4601143073197098295116248308012542858615,69909257002875334939249959605625,8615847119681389467405227386,68344497162750221343874805241213,547040583443329621169287440901182849,29856974733472189069246165476152707,317876058045839865010221306329915910777189340548,2496254565137026954581834401549487125096085896402309,2528404791258953328915313917759957864324391495636360,565232676908339335781865885956937124,36711272116292281423747020987856075683370409,7965365632176601307259180459,2414407931161543758671389886831272523331041799280045,1051739150345117590459823,8534839054684247048303482291,536331471165347983835383557687186869,233962301564954213651421278132505646518,70580908382810644895949970019770,169727544830055051395308170897972666396919911024935240308161,40242687687381390667784776989447619,559878120758468183801602772959040969,366887455121130308600791643515655132619,359576782283967649014792691971842217421,36472992052585668895694808339989382037312974,559878120776602071095822210579633615,162052959838265000531705310262532193951332374688093405877713,8425041082045989695397926354,565394975812547989158280073147684309,44217574414771062262949809348253143,38133366595321380386980485113419225,3010980567156293577258751758876491555902939,281815159004983351772886099363722728924,8424816769656296485252339165,8478009210553350222332925408,308643162995477701283568966365760864656262534625,29856974723800044138097053927773667,94225387176225045088460890468886163880890822180500649556428189446804966,22068053987224314990913578076607976,8369199393371902084001928683,169727598727312477600173257928571228719590225034542638536172,772094465794574496959011806410387358098483168715273276081733441980580664823,4601143073197098299838614790882188072440,529029348126754341461529853155186169,4333299087964585534618404165182371763707,124710547331526497789,1312266398578269158954223516817136214611454,37078542594657232066190901764167167]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 695019756446060986361492441826862990013983704831966769289724808103905014054956866840001069905743638714933533454429565490102656369609115906424338905766151629594988558103145509703993254650403293120475342733093373616178413274019585772065041858287746388052847044523572719524211567814116547125421037871986519455980709111416260224501330656603352039165213679661980268563274200379608876404475293078152275811356736930676426725007124489184628077586938026632777923395344519349467548668278639635342087526276895675872045989542887607002255635226084873777466175224199351316408748128610341415330326295270054076962946073332367562411497382412271092923131739463736738028465599253689635280895564574166015303048387365315929072904587320272729043065208607669513046483733481545273848579837814129072244908819629693035947387664077799109602112749984993421012352405192995735046587307927895994115397568089041766829981759725870902881720778373436822253745656015472028891001046355184322208653095330952308039558295790837425746655199045034514746131058844887105711478638202610518237739066130384659511176659979829545880569496555083779223312823144739654103598684115462641096668270709203406294634515029616646975531311297870098659704759888483201308345661280395864820302486716518981001186704998992684577475255364567246164778208219049469249298624654373884271529778192860926153792758419716715116927568961958823054198117098416235173177030968135905245432897463003110396193136580521069156032657892172495461208761034827196591322317753266074869644724237121961885029276608726391137505118044689648071035088838201866443663733156155380924555018359353664855929614831317202903775284907057216372227098409848815202163855256964952019653655529546232648036298759615367116290740105028451103157248061838035850201396982802108686972530890208985496790542193693363096527540589469992176035482751410624552522048398264184229493886194361589528935238895420066964137392544940246905602113139359267197105860425027231854758949606392903982728865454665846396575429279445746835421448248901085696161253143393788749919781270556782736250875643066064611325065770432302312969286255767224410918366352115173252030322210107949099880071926983201228005388627930129847117627043289853970582060565275069231740110818215237494455492524307468823627589003017792334286839546435968107889437732751559813878528184302209804500088251365893134859584876740767309141899836338869169878126410889012001680821106767790190293922675335634511953215021947763857469604867806885901379788977949777070910737967228332383047845335062839697389321399504662998744586714816657459842178735360377275312783484763326857435813189220909473353583509570994386829488470703626957178948266181366850911905550862506677681932559114689904714631604533455277262458593888019294837499808438320117440139945439105884833854142026273169881211742138592616073814050917273236452960994931776210202865250980542555508432371342877575486936595573701516528378133504905078751601730245773695103774202464022489024914646026326418878917354098552104508429879278251652475090581040644526672583901245096737771790247097567361969263106307372097095537528097619847541440181483930253256864441589017739042012195769029069134477314327602181376663727181114820153697367393025411640092682806062759342083535945795646467875246220449312230777427532847448863764534685415247719938890067696493550459902491305281442042094494837991497210088993847610130665695746369587994739355143700203109265283017220908250253293033529170299529921588600244819748141474291889828151304519466734688639888108729372128427934640254828207764188574144994292487074952221363281189474761310660592665272422405944076669015941983059274155273095536235956592025855962146662856892545843936179090333843057440013312091238647050817803840853650247071815291832999013913576397055037646349058843812303141785785913855729)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2504638410930206119524807686988434405168646,29856974723799453842295492120581639,1041729107541934894618120,8664523288791314746237851010320914691902713107416375017492444051776308963897384276386997315396694792069831783757223448,1048517509358860717889049,69909257002875335211928843458075,35992595757355259388912373816960181220775452,169747532535443707141347871707131304290206410843286199703075,294816913309251991351515999386922427572499355173,576495772315336434556851234006439462,8507248038050211569595913771,8507248038050141200851736116,38803245693227757678420338630653635521320502,29856826167367962137818616701556279,1051739150345126180394562,6447142319150858909399628435975628982694904637130390430278960163819709790262865,1406931369418625690387893446154504492252734043795330642,37484279947431151083997409745245798,567244099596145945448374876422084291,4778969008013945914288986662990705382005978820635062480498686800972864231482575648198974687614875467532962959090209766686381414098,4453450136612995029384771862193160885973,124710595710038120183,567245862637950685594807562069448453,2504629105766209310339425597183171434551047,2504629105766209310339425597183171434551049,37403100767231881279788628933220106,6155208559730273670599878962157263625114503860514682443535,164303309818928353029119377244092026897011034491690871330627,19721992341941900602135886924655322919983420502490322804,1309861528508219086112880831505665932816460311950301147628148619,15505369269379078811221362790498220688646081446559350246668271614294323402472926709343152387156733946075036,4516266421989107470946059720605,1845983221663,8369173125208409307160057761,316485093418338085545615196206823048366087318430601085310640372675469691038356128934486259308413669441521632126539682,4446978044907077190044716046272,84777220636105822507281525392658216848435351492545,88065599320100354073239816266269853642661199714242,572063901637746664343610499368546564885917917507527444726863676320531299639914203232499978747926285450287864913840612462139391]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 115215481834808971984303515191635878471693215779854138141130170192504175941727826647897454850928670622256107242340346137031699840248710409717983441905128233258490732585678115301279250723001953536916193537692191627091537427704403169220515929134790351182418102001655728168324884347744387287765154026704325971604228175423313881759218741161324941834166498066954526782321784487621410699589399102422490763911288466498519748191981689959155012171993603016145679277579375669770364948528921559582133790255704783614016023923470371136099129491983047801142448510675402978780334015705272399893668827360407463968058936808699758141522708463193372255141559504879111124309036450020586679711536667184823621584584526075358815347380353833810726595064871823702760299426470203187028115805783676050170708276198608397960205652666691571993342630040322318092856038141601438424417420649522631950179721731099099161151290050836302934623961295996572203330800550286726568410741944288336672683874280893098800284466967065320507801929023809276869507494801220474006046944891059890717533538049520248866489637050980694836685897450432620504160347327426474559864818547961845121585008918199010867649819381908326557282708093899696391699099556076146556259774700227423564679459594381617604509700533834987349583918546835826713118308413987120755298558558960639523817049266541170911161524582885968700778644175845575751995524378128803687243469754203225744476181969052647568032514725047824132782248305421513227112056127116317646627021624337066277352232997158859946157829192942410346807322851906193086529185017454706657044303411425684693686147790572669501894522464627749061363804117968268823365551804370573768725490332224621923381551146614310935699695297307170695099737476956324312912738765697496178154374668889093034088718718077801196013172296910437397003824875126625546967402342347625980247575944419950105660921278477141882329187426559707931305912110421813466438186946033692887939287275940950938263928616116713512076988861842767113374472387373799538047433034780695400944464384989208968898923810837856732195528718068799613548529810060719202489709944975454710002169566741120214145850804166056492432326676978845526698398070968980024890401952686239608482109509254056149951963412991458256071337018656615998042840461762421692822607106576468299719282626239041166560125406196220490590202989069365918475135723909845099138418134323512705070519465301851932618729356345268951552979906796591624605418023750517100305973232008513647423403684688115790885245096514190563748405942275890900160389529019723009109448811410290258067676705473990124108901901979797563182503572630215322654506240371178996254040404025169604060014612149526662696117033477935511965294704725263038699930035671108165320329699304426493754508344798125003529513841535547488762483081528555590150587247677244096933730621162687045868657867706414804664382096560509693682967218062568779617488621790)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [38067225435891838160488710591369944214870021,6261846796260343450225083898599233877014106127059640760618924308452147279796235,27585225986601521151303505958017147,233962301564917944548433045784204646583,4677450348870318467740678905837886707897,308768000409546273543840592496211931698878585021,69909260629505039838295317289152,2579200715587405730527114056691923492225539925579973,38633434255168223333204980005715704146250893363110484046709029867611046133213646638146243204276554829505155406024,32453885830527166072562766548572363,4692071856823952525224060317288225380564,10750195229504924530900638385899874640948467929,10125714474249002219938788087476767967359899866,317876188718921790901635134230184412847604668637,20721706229928632769135362868149275509494318279295408357,38803245693227757678422257506401452381608166,38803245693227757678422257308210083428473065,20721706229928632769135362788909023146701995238279780595,38803245693227757678420338756772017273739538,1048517509020203082029331,570911811031785120832488057880516888,2439272291520546181833897151003737662167366,570911811031784087796805531636144457,8524416411485473280304826786645450664809811720285371731456913479687867858207824471240777313688401027774028935860427113,20718694437262579516028829277038634400392074487308327274,694494991317174426788466517167441802786512022897006955,32534807470836656922542327879440748,570977825789833797331625842996746605,134470283181817740531354526329401211419010888309103,8207659807779973084289296443145208560789887344,316485093418338085545615241025593842116894094122050883100349541348167990682827138864594769718033112445887211370551666,1309861528508219086112880831505665932816460311950301147628149107,2592645885283025596789679687326291925538082022192577333577359760612950662294448774207638096612876441419258072590209620347,233962301564946960096539601573296216444,29856974740725743986883362989513085,20718696629515035512383206641987005360514857166365104517,21238955092238545688901055998576983454007967999911244836990835152722554362802894208683180541203035786650017849012213541607887,95651750316780996634970163910422927510751588239746417597503082018037812884495706196692201807649934114880213746367500538870895666845077051865,323762649575573181453082617923389484658946521276880346422703485099887823194983127385511546294956681712339889856505014362858697702766647792,38182532481022277509421669056177616355988061513558892740505523500317376707680461062421663222179230380098918324735]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 232416482137305106922862254229587973001017503219268293790540373675317900108217286140335972462963934395760891466621550683519832484227957197107897291557188659741154603385599720812473540019398518376371897479188075838614906852669579684839130315930802227587284435873851726106018856648054743183273203326470261612743861351194646715071499888678797155410625952547366748806239715398732151609911158967392694482437994445173527422919458613296609352822043235399693329697330252802275324638030257857556085304025309086409624522448454189032091165665419745276880267625299636683724424978452683583538373695615073976223616905625382420123066243304709373187301469969641932745890919948613997949085111859583579524139507013222773993095805628770497339018812355982824503737532964063647578370779911263396285777475345763256644821986112240521959758019022831645990292651515792446943174752903372542330914661816418650610977589271604134918677051089626342578926234703381471790775788617053711999738392772988755703360266433246553886397967476939144637514618039737535403749729859308885872814951225412126572925890217757734431098256053569213877563015742382833675483591072999708982614788071901520330482962240783228018914199577261726911378308401224142077696917643197833389795975121114038150466591080631266088296589204668534653419733366138464875673380606796312924023413006159809927913327412724898734314097616805317146616089228542471111611272082709597669358211800161853622364033674254873938152578724529850846723153781385902452635393742401111298804891086734519173375608978971278452939296250045403270276526850767864737461508599980322769782562724946149404886039365339118357214101853038307259129610143153779871440683950445782451355991327990907453129675759388409573454662974604100256181071081460424110292647554416536747864135566399653464472245231566301453940864678628846299435288709097876241854687517524875777681384472125008456992431781246612755924211612009644057556827862135356440769276806811771905188644244971811828308516370790871211899524355443715792972556436527172584467952012132999004324469614103614557189468494900594647083655206053319117234306248260150875227410478588399004371474196605425050998991101596275724017422270502440529965993869542779902231182097650346784522238058245758422338099908602043384071589808003702195393979155135281624133969987921117822128455964119822508309373294391625357640277199444459717349312486152069203091706295741294544237684851592606915685109450469958130171644667528037483482981571564019132884480612494374390463923947418801569574457184646529512696522674024760889891017934567723023375825361742710044150706065404839064255514003314285138193870588101293994423327662265884363756608125810522755797682850446706366521776902649726365904081440865984649573806628121503214652995328431026023104269918277586717331617844366572050605405477142855001611391143733881096837571077845805570693447709464596181317067006655241936181407101944252288685046852737588756859518648598581126495144856622574594231794650187951529738)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [154937015138809254694170919531910883788521989446207,297762730888598233683335595109912681039,578212200768125867850180787944462985,75535111955741495898484841132392753412897021316962771097000683,23238743155935197955665223674300670464323132141,281815159004980933183323050761953778590,316485093418338085545615196206822744816660403099679850290204779171747475249668322280641397903850524611269123914177440,38803229741518044597930287319503132826180513,316485093418338085545615196206822744816660404203999710634214209772838896028156445165789408447926041755459355976768434,528804409455347000355622547974364083,7880733741073656191928867764,985574720703768204152118810611526589094837,4391781955624184819130839045767553981369,22068222385755726752126079846456250,362234994718233369408034506071582579644,8151539913789796376506342334,300704261041001535493537171459701390906553899967,366887292782708737477606301156369898433,2967429076082324603288062675563905038326722,1040547699220551036466964016018800978815610522850439600171095784062167644027547408561768607207812733809711126780917,3021869602897763608088399082635996689439735,70580908382810644902549455969278,32453885830527166342785341260569599]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 655976335375104737603304718415397803186053748206760446723869664586985378728443469853435145095365355932000789571573878455238958825349256485836920194096844906009403509107405516906103612200189623688806938970668308950740006697446009160376390723936091560782514554478685736363001961118812823246342341774245828497005550435562121550427154234769120586275336851016485225430390102230494996057326423425824920205321064156906908632243485021545106544471204141774046344383142199221842601153362714242338230094488624996862238747523768700945298245482528921237243714014110221979557225647163906887354796293922394833602965749173266948179669518004486575334481769595701334660177477375323869870829087027597039497693226318553638874029236347026885143911084150218980690823724937702733421880297645466524162861421952422699895343832152017682100918381035135821090614133793541310243325044953282063193560534349892361473819424247525136829753535656687319615578796177627931562593790259672622439176136593238761530180024973690449363966311135059436603513575481384711223984553768814793191306519724895340216536762316283230567453148431662148490925364033283333687780275178026022673992144025631727112660991320086432199303137996962374301729523169105391088614931775111437076616246138408572095815581053247161730747514807055917659025931812464141886923663885503203165448915934628972736155395833422460071909462394161112136592990898536645057051117614768726850044799203588774455479445362218882098710818378196557125641053149761526335297765444462579401310415329304368815574642720962280217954555508948502011188781412101328097460393256792784070429159457482808504409540395926080805565404370648090098361111420351084646048373673504938531421117509944485866428670216789940143563014835366070548288740098801589244356092518726380953657823920956553806748315060412337424804254414308338420163648063224994289535462706784197521758570307476030742750148049520126636378701473239483897963314681338335301254297207023846066248298762332975418170336620978372967915037137068449682075682796054478580181864491057036537798540995821685540363548788837609937021300207017270110311524808356726251871908242442872960151423028342789483416373076382747372863108583071622641246567487723230058115854090773096044739378861495152773710533414062130864335394312466813755810828378292092710941112553259288541124452012263904533093219716499748733369407631427721992723845385517350557852498600881071625308502947846129053767709846245457785018326788882442945481441902876243202021996120553783789301704548094246183039307634900508739696808069028930493009817230332702290971606639456164687139663786059478635546299829622155017288734594414138918445599149764322872357405522669960822677326330015183995686628816255443161763234824472871301386747754541817727303283728447370717236442907743630160145174553924035917213315914702282873618534169054052)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [9144400007775491243421273071796042681582361606,8609122225337674333951574607970674652257197064,1116259766574067504570180124971627593473091,2314082280026759870725047651201911092255815,34400957528725801172453352184945745,8615833542823565050775149655,302790409756199321472678572911572867195305303133,169747532534712554909268846696812914230919361662951125785702,123125231877737225321,2967430405310508553880243159746167185710212,8369199392813455730207988880,8451637450077722649916710041,28204124288391254731475106550402873989162209281337029954421427366360721189935740726640130497698,1354812982023880568596364531583274383218073570003400152699313317,173086936721102476723399191274286866193139825902307137592492,173086936721102476723399191274286866193139825959482280025282,8523184196511125708978075642267423543435887425812152264847019597516644275042339463071694418721210399705225353784040813,69907498015659915682935819312498,69235817621356081910089396624758,70580937397474190655024633322876,8533844848983805534307720573,70580937397621764607614309735811,85374812417503805733884641100555489375874628401213484415982985,306806014093868873568729236397474122205207633297,20718692245277737920531828113189788387467595502118346147,29856974723800044570495403303640484,80553924677041616943078183348073366783196692958853518541102502,29856974723800339592255804840254888,285804384960600707011213509676953443754,528804429267223776993679060678843819,3644650234838314113696827481517,1116259766574156645925005290858644043210162,2967429074622179284755004903104882909027766,1132588002462993027005387556069972948032952,2967430406040942752696154964602677319802297,8507037007568299095548763578,90989004122527889765097938574527782651182913265083,89890959818077196777534282937009072379996227509693,2439314832576714661781899693642702051614142,5387806432348279205700546338239,13364845814587690340936718302864637510997961252926511750597,6447127103603959190851192259252646939687515913073112310713070912022057976962516,764472514154177387165928031577897214614203189630751710515663050117520399837,20721134342616115339245417462234101585375123070116797918,20179921358733400697356446575370663819080889940622548447,1287202229787242297635383748106835897103699302027828706,51800954415977086386909639386743020292919857672402469057736552919325056665231924708,764470114718924010758986306213554469867073235924898104404712231896208219623,8631829106262572350326595003270679236843475187073389305322,2967419105087613117273942953059006972075499,27720541037994460742384249360844888395191348284111244237600856628136254961,294727497991594592443221663943957535976337808882,169747263751407935020244062775339014212025499760053079612917,319666223145448187487638777039281394124935797229052978361564454509395212293183086312981500913806296983157091337788190191807173081946267135]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2360109898600720581192996224464566544346302947490126922458773664915696428512089300644773186212665039901836870201503640213562453940068074791869121452143804061943877529502373735026490862846958870033789110488454793504497233645449702645985218269966136421380129438590934860572727119740395735590308598665992192042706334791771468975024054378985274141085184591074751562199666544435252626553988264240585257918168476048281616935008195219300554656125743317867142119805965442938821461457783448203311616554880102250309593533915284989027600851871915228074092830866590937163478727913491355907758225159802703970715952209884035158088831870230786849899365994068035513062147290324568098957196554454824214262957296152692322520676724992828329355992682063996250626775998811905412916459311401738140666608100747109420298690097106564938391256023000760064575955939651018323668133639967017057964425313775980731061039242636613808458026696824635419456026858409743816455714135663376704461702000128359290372462199109279502121554480234669404586896981154493370648694077444526134771187165157017165347602697368946086254603431964045079756304313275629389906045933076247028534945583566015922548327821202713424917899921734925655792536349366402627589449404022381503799372819016065244831734394960838294700634403043525639941626877460239189101193177542422273913431364409278921118157489677884823211058816746402251253061197304184243148419458292642737851901238496055982458382522321393985127532941717421698374813100509806533796614712052358699890525976471751773377504606475907229000195085550719352172477421179563061934893385056852609190224414613586448401901290164214134382360771071417700969046541777829046483356854828376513545976132284732059273454676876672623621403049734324664180782781727234158234909159409685697882986468442515145802332449545620857819092910916077632092528629874129548722828150777802266312026895058170460696031814633165261617165904578189362865963104330027769658913506642369909631363073909790409913765821141721469271370205522065717902429349046275794622071129754460205477341104236698457143981900275244035232186051461718114881311670025889629567955641259656134261823686455484328573912601358413687653259946328946854634197075671852025265605859932455908059612749829900679093203859534922683780439348516852516053513605506696873160041484121335280848363543822544390546951088212461330388047529037063020737057382498758185335724508572140561828657355590652435172197832213859303051059411897213841466415612785968296834669215936188245946893973805834228414062139371552584375803164295936045684126671918700774206367323005760896626995979960952682939314317352877711781144213242741277071496882984895669575071055113544129274925939584792527384841695557387607871936988443560390880293925517922764975839174957285234558774602912556173766321697187938915662440489369284810662156862747152542322099565600671350200427889204851806087053409324831930180479178220707117704507704214231752011856219043455417413967510577929527891097874859730181086329769299760779858620556989260646076898)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [81962471942627599953677514275838189497840244185186400964714110,294727536103886005338456563266032829061151170187,3464766216988358961117589063568123642490273823863591334308955667930778,787115094971928975686143924322394926191062517993802670174180923439406128802,4736724327786591513478630894235364531897,1040427758363174525021737749300222600517076101783709993267458446962480455355201792090282767043651960290923509817079,8615837084598515163938791160,4516285765982884989921915051770,37212286064288032692953225855205247503408893,367550121552175152984178522314863156991,2510084923373220425679951425082609582055168,90303099989645240808399796356154041424916335211985001047655162224254723,1050648615683406247229459801942872123314858415070940040492140168630378356173998495260450564647509243242764090580741,1057562725047092412252366432819819931523452424494926134191502433250569179543935902518007694498754002304490107150088,37731153544924371732157023054657650547048809471205210724479677258320500133289071587335012766824400538202506632973,8451637450077652281172533007,559878120757253355600389289494290195,4453598765664889211439053914544022593311,308643162995477701283568966365760864656262536992,120895461284069652254504903797173536573682795306102225650090122007213857388906354830623322763967862525984349989,120491805527655399668461399319600369272102599868008608172312306371481758962714781504402999498620480405150736166,119647798036971053352188617230129201277889463951994680718776873678587371344314219095033232671075954152498634535,128656660600580054249795921706875798781338371229447688972818122639699204401589787421132265547692527849285197620,95651750239144213113408148120419794968180412974372947030639966091215898691528874017770752965316290791080819868300538049164386211732392091455,4601143073355558255924246935057416068929,570896480361783624690214555511234372,29856974733472189069246165207654213,244591987919657471765626490882205589319,4736722380605930410362078749169836007241,1071090330323869692112354786871082623964301917171991548888297584456983420410527466729141182569673414202767444123471,8139956759090802884105264524930562237070908454457030828486620417059301803589095442078176836678545808973746477081927505,2504645057800341886315318076258040196669268,2047259024915835941527102356384795412045665,319629880035037730313933567482963396520882166755992034085508500317531276637552000492308337985984003447379051212840923934274266650525146989,2532094851809704489665108569004466028086477217778972074087995793295861206320640867215368305770585271508707536198497836910,29856974740725743986936139547647855,29856974723800339790471362243764157,20743052159596410449752543932702373314501974869584410241656885327267825290054018937398901912831215452148143077492704403365871,27585275504202649700521749582061553,91999214419991324248734807167800102542806768610125893704778314948347828986632230836766704587602202647344842251636530211846158210626757339936176370942635269005311]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 30245156541463582238310807139901949897288511059370719045533201791864667287331178635271490114263278518295790477830262458240027655861600193327960970463647613857268473357527039881843790848783073969942325788825620080666349820632981965000123140653416489082552615561216044748893099676206270056438168914989252387193646055459179745561896362243398390802373501518590151751073059546302287717026307938721160386315249726628177715206148026744228485728116570365941291584143437832963727557347712064866362266994527490526031716247081588621376786355089097744720121985357237361210140853165508730438746776919733743736689770795152348514671278248885034309033789056562014650534321036346110877396567022700179267514008333644646996486536504371217236654634059191779337282029769546588755747827335693934648463240791060436582366378687630361246786823655436328380953612306129645804514803310359076558485454739372610766329240778882605320211882171746741797549959030096892809657293561791086844700656481292547617528403185904854273045759848016513203849789208566683030303776377043283891769317941791293290848841959314964292796104801831460835630125704821872194857181746084196715335564288706954230462163316721781102323504678137817449181192100559500983388832362733284175016963113913800941200704304061645237781531998951309572965506375227956014043189963154771842077207279483627761438137673232431325274218939253831184526256053871523356918269878009151404694244122764794984083917454123759495450115519063381618803050449597679901789053199597611175394619593201168810040693237936073341091616500265853664027195288129410647107467262608614625752670893883329101180392716257090652020344924308811116981252537730783341910627694641821007422181180827347192853494042752775122780545884470816131374425841744759344719395555621660495805658010246491100457919563373009340253847141614444735062615425500149178504726274901426703411834664344865749888079996825107562840078615091061978190499261438528483725443100459685797676862070622045819139558081168808580305840180529763077925101927401616577383330447840521375015961635954939867223809569303963440233347637931402182964453733874888585518290675294174554177738008752014727081424011525607534252863722032853595818129657300859206625991672530455511370982150390070947081347971329173499997383994763505114095109458361398887067953677115883818578125722966321351462962379257032378486753370843065537021174692185389805564149182542262294659460521001907913016474494444307769338685202236903770718590352844935296186459980780073181086393437389587171964881035533661821641104271101337818087579001687253354429896440956720406236680373501863070445918505378294119598512414950521284225063136378547258321424299039233715719293394434681767876302141265783047810306950676464725840171354436097563107324093258255243729979181958464882402520435725220951769587923532165723994556686740218686955431354325493406546043972720683787306042488369315673957467576)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [34401264523347696187571032771797008,244591987919657471617944412317443072182,2047259024915835941527102356384795412046068,11107018054345552216776988637405097132108652864,38803245693227757678422257596473444929020232,367550365178822037176870511019734180337,24309140885626566414948164072607541318466511346,68258460723429787190439393313329508033714803576228150726132185790794083383852822772035263876877382912269810664469824643577,559090617699204562268047392302348878705504449458926826910756585247802037859495191050766385978330165360209396190642019854557695]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 16129571307862830665005477940400802466688120503703831033263507515907916912478443379842704627116481136484232240548794627751468267614930603840862315974438146787954192999836444940900435700579521332769557574343335282805256803203261383436440672023739965275722971015828211437681754401276309307549993657571709044823602253623280366911044689874583679883819365050384920673302890429341765282243249333381341487021340880914480823318714663256459277395238761113697639647151280756174119534316796143475748460830533462704633752844227445280896561384827510642996310182659125943712067434174804699690306525249625238126590899193813213380669011148477969123297878680052912245870342837536595749863812361263506490626848472294407473093734935029313983540124745715115293632693229789540628146378356942254632391838315811626647822152990139493326327892036785913736538395070095706480975303604017583788611870464328098104202103847263530691203590363025273872432413205263902445413017054605495893309579879617390641125324212347281334549686389804459578671228467523323503495526212483400522317767547081775057796185870825182210418186947271326300850965904595898190158630214695449794852331981324653767265172181579045164912396076244895265304172975241501777142503800414777171630739451233274331814490823351624303931898143311933978978544289109484472022761552283932305534214275085756451644114724053734427507440540050003348481602611115241895996229763034435163138159988347492938764428900564626294638111893950279156457839632661104689533108044663378921239876048743297539422985494328658752139069081486787191587097849087612493729903969389480529757872340609803712720869830158151646979080929472303523909896777776245569416829296401385665936042128771209592606222325133522723749782617502721436589799384325396306766705360617302306458141234869918294729197736881259705499729900025307154994201569751702136741883354806331934358584501926193036574568253316824276996059542032652308941253458029846234769879595018347004321447708102561014788496856898983107932958132891676755763028510311544201644071830631057509635233942552083886981410855673887721013336203337443739969973070686982177147938551466218794156340274389174819352908668159877670065521877046531968064827814638170151075277033143991926865184970220800015762322149799175235967879306859652034382944423202285145050828115789329841887700378618952682880484680191627805475778696586750930131162470535160993779496900314214368970345498587185210924501927940580486676674122253986155552481187807935799118499324600574838343991600451149522682139599857268754509687312582693915718670483690006323218296717277494146865662086317011533224836222229044474989868846327252320079967466834456512088351219725292792920464891454425864513543152109636662387572343225483816382690985962569947288741120802495993093595493997006581457)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [572760915008339202055508137424528105,572763808951891156921604470799704812,173989520266925566871724450319305448668396432948969257883263711042968683485396590128007865510438352240827749299816477452729950961,4824324571458805870954524047389830484034344643101270372925788805762971521365370348060764957787774936548223452602110662983769236212,2504616476883245345414067489313903758189301,69610107143990903405333585482355523013171768521006503828461150437150301589421425800024352055796370091883937597098746290934,572048045016980520498869773617947842687039229118938131844189024926038334549569584446669200545601377134624996788029244565463799,8690642723121028803978384271630416308675672889700151211305960291224159756914844563143200620661412251457197337307357944,294861819739838949280120990842162060450134336249,575849358923450520590523566881558651448415774455900826594780083373180843534892938764026035034881610035420343373095501320790778,3022383956111803815106754773034801228175776479394064924530453947074480960233538437417211086228453362731509479537850652578139504485115,980154761518866869061129152349218416868470488694740424448220149174987746052622082826512243253036421223907187598076,3072292010605978482579166228349376734837632346750829622883522579525544143774039698631930625538327875137262521335155916871061039325949,24759369370500726861772880938263257666425131594087967166119193659236788121789830979687776834079088026124649765316938378657988513745707774,25440780674527858321662872008158261917381670369732327847633090720968637454396141532806080944123241368837864629322812920470677202772534015,24895651631306153153750879152242258516616439349216839302421973071583157988311093090311437656087918694667292738118113287020526251551073024,25077361312380054876388210104214259650204849689388668817492345621378317810339442571142985418766359586057483368519679831503909901958226689,3039019974276528704264225258139659730396395101846319823981476824558168688080372191155450932665078200200093826803619074009113349432066,294861819739838462502290503202071885714492859139,3000202598558837296230127459561656558548284982791058391929090110429563989771093432432891290979620246106730349850159424003507711222532,3061201331829495223140852571612804400023886598449326356582840661203085658542817196139770727913911316824872956491310302583745142694661,3111109386323669890613264026927379906685742465806091054935909293654148842083318457354490267223785829230625998288615566876666677535494,1071090330323869691645009841056901546568456916988470569842006455602580283171432875798681584995139523902336445555463,8663553843824311621664101287375794439859847177898961176895053292489082094058305997363332686872164699304728859703878408,4671455213351515185629630910174900469662404776737699449437105784500674678286287333204230012434965706326409536333864265588647502601,69610107143990903405333585015075757875295594011884597850982689173399386024688669808367800776476157586083444832255325872909,119647798036971053352188617230129201277889463951994680718776873678587371344314219095033232671075954152498635534,86955857111694481587020154863595216984404544533289016540569812658681600417839394613042026435984758783663636997446456347641937271390825476431057931838223,4763388597519709256171990990233839554141787713408466324914657821948940792011507208902991571136728089030675774353194769089424368400,11676239052341430253276247317459920239423947392029528915154357588802439171701186706278294900781160565863842338114769042215296937769411471,570911811031785120832593610996786069,29856974723800044570451415052886997,2592645885283025596789679687326297893477642181089979178540502960703328403044616141965608009185058039263530533756673827798,28481961863023590940691387890531012073762985004200785033929316748972514976818704345884128289757,34401264547526950503678560564978654,95984031661132919380505653449537085206401204669560519931568702361605828354183142959559163973635552134218248270142590938594964733485893690877978302823303584261119]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 5239696184338847902546434132527756951743950884289903819385028741861601224504298141709019508755098448491604670417741512163445378837489290034081299713515731227740813586131869605285220426678197028462550210143409660683618614609970693413257762949445985489047670261960378296129609098801380362284142269337088752121353917933418830021363459133711239188133911499451546657012247775927069427709173328963534720012805414443183510948760304220242197292586894666325876610161968539750303418581685995857405603529494340735670542280727614888657041837887128023360712280043215353022141928422061827521177886178008924620100559412387617276005624287487236380691040253020935053609232135039097380592417479735554907139815542602365242270635158897904282996152336599571466109989080845085459311397487083890981887629804463130243997016974653946830969193301888688138306448893661782301226658821829076973457156979733217984645455135666672864191651567206514945932523407604211220691844311639156765511983584063568386887318166099810249421931765719247015567526967177278079247162326562783515937393690061503910531154847300561302461247895219237426961496196977954933209848236053520559947179282682517646013090536546537460554185228048941307185326006454617226382287052065226984711639274180765684037093917879740107769983971202020802636522010669413599602874552559961365017278163227902677914461763055190223527525796927763395564198957504346338741733746334998298505923923795238237792003059539005101397182285920075840272197318717739881563856275919895485515962679649960894184277492690921541763501886546136411493364510301607502317892647028583111664412626741734137389245370396526347461385754697387788123158936300226250258899805785235304731987213672735765407411222244496209582248320298663086302063213085099575587772368926821409356289955446909466462589511239137209827761139414160596448316005222674852085762697709530051999997254509328942419810203446682190181751934228311033127235099980515968137721162988635576760359999617269013546790989026434220147804854928375913002777607246902941461660909583316268179990479641696532018876163063818066707428102819848435003196408910480288819329049758434096485252243025296893254100968463891645825962934117415254274238566110250795800942570210161386766423591335825427541237916239035583752151213259611907131793443641895386676703015015746124498688724342956387357149748713381181082406209975675841012677059618814548980105222340155911892342731026370009617704916426998505825614491753605916477408006088288554080340368792632518264071182223958131147995208536961697351940374265297052689588800883709940232971104220292424290579008820817433879592559579282250565728011852624256952934068847936418452789568114209917013752304988254388744807160091134155505530826412714259651491789010213492976534525997107643810563068989426562550355243424464904736452908657285510228424887523394574724541202321694592314883689886264398907674090591603657497599447049269592342192507972442980555800485853804130778348829040216036)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [316485093418338085545615196206822744816660403099679850290204779171747475249690105670091006404565559063418255267964250,4199373111055454801342875608412,34401353679209779051058353301923165,8523185098791835952829443009601334221571252769800124522982126367033754301973710646397824158428180522197764535532758366,8577362857311878361746326689739031690553237411297014512150555270464592169409519310988518774528647281203873649019430239,3022576202260457586258858927435663847812592161603803501047539473329828448260266026262279341749445060190474339201474239519860642129250,29856974738309073029397391865193827,4671455213361630419407861555385177729488113520094222263752945599400346056557169154888216817368361687345733647680108098484124624241,35536663516926800193920150494356851,1038482426398829167846772,35977477782177074272853764230447336079336822,4199325962653197797241613722999,36347989610424589054654002088650104,4199335635830786269336103495033,69691383182590831029883487757690,38803245693227757678421519726710496546956667,136262178536884356192017247419265721724,2047259024915835941528430521958102499763581,29856974733472189069246165207655806,29856974740725743986883362721015167,32453885830527166577005508574848384,1050918240397635589228058185174552110179713,18913209855811595448959243808854784911940756866,68258460723429787190435565023761816995088552845694743874769837854872991055190389243830196088411332223161638277649000408453,126764632968600561030,69017936546041208619382311560583,2967429076082324593615475382930757362558345,2923821084786264716932543426334345320834443,4199373110760162767775937897869,1339479681550923615211037370300354762122639,413068250387824486827615638983918553519118832420542335071835923857,4331965722258202630602662773142931482002,24665952808803056385212735564969915102562198931,2627259828111571688148068092710260341254023846086609305959278556136372514608763903903395265252095086582470830241047397780360262482524337448341,233962301564949377948124805230182114711,368943354017554176648773764804313430554076334801758189360910581663195206553155395348845020466037430001683424294964617710445634969,8533844848983805534306936219,313496052594898312578330247807572825768591472653320507328661833668043784630017031344061523622493350255727213642294193121399052383899723166,71879657775652450858650956189964017512516461358895998770880617911332158228297534507752037522599824803631669885756439111073,583287600305674964721934190460553186609778430695038177597569226615247597335954989573198479528879330847522600119493667636487591,71879662700903372198596710837453284908516572745266403310794447083001675971608859706612733929240871221167172682082435573164,71879662700903225407960857724844030030468186993863407579056511677051050422303523558568772336516061984689875565762710709681,173989520246751739699170450083494089530715001424888188106194854518196470725848280495687760462411699174817855967260224961298671029,712342381384030441700655975933973252910663628768543199990493843324619951579990078429024695978755208669972021137284114898666911683184286090489406645640209856,70296009878328202697223307650384844787347140393381266619882211671590724918275679272316818021329578091016099104174769284547,1425322149861400342225984953132952294320715187958954667303740400005229238560917660833051949549570609631109897061238829054818364007879,4823762508591078758699046946709194149690643722293681501298192506313432948739382160472097150329941011993772098445270827009518446025,588838196847034142652146343061026388801828364141747150473160244417906390574206195890549483251268142125341267053581975676888523,4762839590477086539975267318148224249449775882052722642718857461493160244150366535216154160834485804392530656542483916627554444748,2464382518668588766438062212812398433922353744422349,313496052594898973765441231112245969525243266509320543862713286395161622822470609065029089897066588090935472195898241926472565574038824400,4333296491816156267204589899934207157720,8139014636096279536657921096323321696881897314821591518750306137212977046536331651678624531809038864547623162133718491,581550966654266414774838549771009906271607843095302286422234277775208368309332963186189773444272367682221637614253973864293853,2592645885433387408611872940411756108930955800615538445285185970694245103364594338299592948174092713054458140044357117406,1060869473037234961423142611283009803305135850793475489661372072936152240563775598194375194551999814994231866533343,20048215946120654493273706506240048125566617399523911137,69691375927707477293315879183846,21238955111941954098423771583736846686068057553115719979619745690063844604031377389546699029979058832155101297701109394154986,71887843543342032521951158961817123960574556511773117758258288217755170634031476606738077784617535079531644436271065048555,588838196845801326891256040332777349701382278769075165661786571256462497654177098042965295647384401714346738172567149191734768,71887704405007651503946440601456770328438307323943818927149742025344086891326471007213106227989822517173287837865974277622,35498353562520027586880086553607694312383991,39516262470129968996877842411521181267632973774191774855899266693010336335044697488280529648553097647943525805501406407992469830608383]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 67972146418252028649495272544005428196098280036345467264609764657478051224973174344100230947706390395119872343392547083971586598069739777006060260530162294811719598001258268999015862228275173949896231372240675706112514531856466776639808562733206653707191075379293442778648109832760362459509976280212960345500753305593759344602533794213394541890142655453999973807859321704010983338671491399626995941458146505226871601434564488846969586416935383842918571886808329538459235870278301227266315838581615557021630785282064481369935714543885647779307885726834941482237330144678572137343183548934271018324019525463415095900757349891647054439380556604153897885863592375468812909948736752066796548561763940754260465203259557840044810227163668819406853375647000392072588110114247914096671420120560345396021499303788267841571325547115113249572532366679381644850441316710462578882152533308282467318287086025413984490785010025427110379040094508455904775851917864188009737793502792502532817598716280876075752908998073971049549681327969933019799397684240011028072857232012448484313821633844329942302766585619400904552910162896079523358756606793441565102231735230265541397794589962744784810318907742378570338289564720276045324624825937905582235663093066828251871186832603212989199855832462034807722565375162862416714105557650618644194956812795812515750208744236970601878774460061584491540315106428651267193246743400612184702440737908420246435688454024227806534285133226505616737010333342097524459009533008641618491077152464087734732686355620038620746623086955893254481459031719243342445210569071961033866327613446138823982111075552216624024836613458469070686897705367348445511125453402238627078791315140860474033655122659238131177578865599646997022437864046652025485263577799626630600606168606982110401666919768335424873796804401431914792587666999219889665442160545668423117303337291910963441568300591682179987524882444023463944014317491671071711347405251026491447792844002483506430858689354706849689976804251690481695796084603647290902357159160893254276880143673849596503359541091352438902802309639277888870442380678481573331213381081885747542218139753094800827739573399596107953759641736186165390281665291673014288237371796447920326008308482600149021226421558087159850030583265234219243105966905481980755838452154724319464470877925950739012527965159424726762114372009327428753161914324605226740873007988914235161164272212106071398567098627387058130531471766706118738229481649345411918588022832734727965776499132733584168232819595493484719028059533436482334780763217026869573602820675753974767176976678053800631531117057334800060281861040821909525790418476159824461019353893476434859546225855347247859192384759267948593825719240161098223601705118994072349780009650940400976950542395181283296708525308634932591563696150287475565580540705201810577310818962916678160378105099909671417834106409242767966517951300666824416558159936446354780406596234872684755731626006989549908672273491208038350093975794414650671445745603861651302363829896220)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [588838196845799222542015346481922294009595387927838686207956059168505730945683490547250175893960544963561778474912972657501699,319628754331143074211932339129870581396902622132879523982709760842759557556855948500572968435040324936048870974803923363006919536302728708,4823762508560794619391620383788496229718488068959981558077699597082020519689774124429260191911070043459398006379488596833601693192,173989520115618166283440754763034187392321158530539589030618822828403608583806069050446392237648146420017472368662792757798086157,362234426345247027546482342635132528253,2967427747260402916223941404964564476470971,588838196845802529345058420535390029115447834909633182011251612316236299787154522533986154326907455128233911174143101542442688,11010178381725551038460144660317675635588444486701069477625,36456595354801755629410195677711265721067258,71879662700903225407960857724844030030468186993863407579056510873483879735619844065801732889826780668041421497500038178563,90989004122527889765137558700414012893125558773508,2967430405716394486055687212578685037160198,560974005893323295350210294188207332443385481223910487374488660306935098229285991485695927080199021643610958773915127476496136,21238955108246061974996394473162857308385942301771819820082975293693838810701812279371614686863702922954475128894740135782153,368943354017554176648773764804313430554076334801735957279777016953673880924033727270537192628981627013387848438835098389554767626,4580747757537991202111882463059470193427741098125291199596537695486114758242615656602632522433005494477123864675037436775149709067,374358724513883893171387855007717890912350625964579349028156859884561813165841589815537142640903774626859315647744089740783232780,575782341462191963074526845169483987446649409817689557535374385869978162940838666722060903148936061212120780904527393921804045,375035645825925107736714616283143448457134912359934772996704340250922804696067572633662136392394043078543249048857713659686790926,24759369368469136434195941810661510699318304423926984674157395538086459273967860582511668197121984658581281980661926431171660304284231439,564775319799793295441864087451818141204762026560873182125079718754077607214609345803052761569479254544406305358981384231823120,2592645885283025596785851731518801445029980122192039311225787615911893316190402476019032685971812858130879901348302792465,70285930354271461512782595110873421139280321699851621192231338301869008644513389964774778271279943659154560115545068381970,366235668769389318387466719702611200374939189220314261405587095488229914803129795998037217623020553206652114834380602713940535059,21238955093470309651348463127853106044362389918642490943776243472128196797864255767655535682008134809552934491133334280840980,45037030519720968829196016211464041817175176770562495188633071059016825034751643701367395698765201185223938873317206492555029,4626633635560179761584509775149356829723616086693830381148561258284305464696413530275444306051879282896657819502435446290752055064,2592645887687988288074752839185657481848719346896193692237173046573244436035515002409617053899243751503836094955014694681,71879662700903225407960858091999402859551701390718671079837216765233080677991566539974238425411191586826873587014071068447,29856974740725743986936139279148832,4823762508560787231064189718379907432526605417297748253799914617925018683494070151951068923579523759955242662755058492929963304751,334986307780572511162164447979157333808,233962301564917945138891001122389862194,71879662700903225407960857724844030030468186993863407579056510873483843815563307942262804510589105102884274310280944658317,2836760639152245844197414801101910550423438,372202663164069242732033835730715387791,547203734058751621916534373034403731,570245997723573631058304554464709529988086520597863702323865452209555014439234559200774943511503445701522204503817823296006045,4671455213381805481500525659738443702114179283338711108375009423882207644825165384320782020845552983963093774351889516051256420262,244591987919657472651088220817162938279,37484250253795317373405635171952553,69610107143990921760046942683680362547373842846418908975081231959174193092595614707714211237810248159217736742802315913130,69610107143991196979880861492261755845881279096851804562879932152909041603256341138459341855987216561444109957884702468011,19787841759713334762035313246147614107867042948435519404,570245997723576637192810504971241228523250410949258743197528054862404336675514436326518960857193352981440632069024003760695218,362233777308130038105880238570134939572,2568164705334340321406239054936105336879157661282439942078671777945688850454334208665819187421670885405553809552336630000652037999067217897401,24309140885626566414948165253271219629915744186,4209276636240164724941923821500,68470285908741603910680776943058806399142389014446122322441937470604602485181447314706938358171078312160882619906128979903,32453885830529675334199533073868736,588838196849496918786504754236962176475908657506552917638939514930838713269212259169359183936256350549218454479656752508938177,8690643625126512489481628930026944580242841661699602671320906614001798619502573791496334790011441413671192704491562947,244588337076025294740854818156374828996,2003697565037893440706377970174856447567813,202063663837450971644475881482674824383976145266637,1502724033092785000144879726886449908735109491718203348,1431755165335239536837074561094040384232651804668874226016888794,37897023368763413118884048491285642529018394393556067963642465057415106113734741827747326731268758580135752191227146079690756248938459,169926009045180368837963225256016440515833050045150914592120256264606259409702624570576554078716615768541520062027008492003502054,52585105866559359458276773288977550183681153490842034412073107305351755697922971700893693971336341241742756766955549391781672934793252286041949753944063]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 70385273009785789116809477870681165181519958223612358898263164834542661211836656419561702254874266192679983649761595455063991960473849886346816893622405722712708648408333366590487902510900158159055300295687839926096389755000782571692797826185166524469485205631979928964135643726128091441045236304839506510213586426856048703956567414685759121743294609682832201766067304005052746630898661475280320203352516029431102431447126056267100104217656516127596107138409108488859138542394948392029005172006331564084521743529900261223935228770061377693607060436611646245753075813979809862683687031434414886220798243786703443202687437496060837894492016947056228826058667699316218589585311084979985046508590614393098751635922305221025920862929788551512598997217927288082326106071331690430368607726968335487954611564213993414067064549639937945193340568406324392195518505297934470604368195980042700410541044083239020395155126863865475141689393330816696590660341466431832098726389994781771775826675540212106185501976784460755404861015818069085723620936924023091330298485950648304151873192846900039503207552644477535923267569146087706706298725313037281686766116801352926408839571132681641808636993110790096522475757040334463181473356915176976489745736635650325748042782844975004992690808105837604590891624096398131846854973175402274992237681488996818459516814431462518848257009343116002847336014274279074198467143459028869783913536500364092388335342649151243107606430683188047446336039471176867893393549827119603883054631584824948366039632166640664668187344280300486241072704832918828618014572398660707116987567448051562981864011242709364503067330120644639511654694184127946100631274788954334133284190486228746831664658404710316660722363658069283052623284954959444539521746377688632968799127923008376715681110001684416886217483485346574368131898384579068008827341762447373502899287180552802827973701872502998092067190218983507161394865391064717229640897955496477949095484140038251304066647172582005877982702497782718574827300237977057049999515250724105784832982944055508541846083455794726232058803163642134158939846182729657299864073484226783951708308069758428047197200121615320936795258191528351383443591876517973018867971765487319663766327765900043399640049879705690902311852418607125431523101239664956079124177246649829962658929381267073503478419029443556111744631231755572802894914587650581670640682224383705071645922171174582791809367075322304792337408386443068005650097334138099123436828400878808004318195425338975214087392875074874130226454788722488082900734702422523400466317413921253038419260534903596690747560986986120272518958421837669978439366115025194832458031864943051032323427126793655854613067269462883925958660136237368820147901719108215623443877158365867881998907924657227679989969962253655821895195969069585300723465095000657727837881797897838424809158434194696530592658294725489860504293380954337668435918218756864892856179997711628125813418950880779408852227821192731165294033036601785604786647388)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [69691372300930018442830211557520,587020292931629195391215355912572793658896179779477379136876018042492383628135836726833137072101128334448259074158971477665937,173989520327447048389386343510241330028152000895527550876529640405506225743854973029425676942055543671194460487889816158843545746,71879662700903225407960857925125415678230601203607600285340957811896789868878068887861612814300275510214330616470158026899,588838196849496768039420998011793828808087340004564634177564333189148601590765511346298876357131028783535708647552526577674388,8589247504806682855256205461,587020292932860959005028575963936268442300251263595377120127455294388102684688213224622665250507410143802794319773571395725462,173989602989729745947127397849936296033768663001963924568928231909804814809576939129179524750713462313901941033374833665550428311,69691377136633296910143003404440,69691375925493147428529279969433,21238955109477374668633723588984620898774373512557232010501044518551234193752808679600819418276310745473774154087622863071386,38313243082525767351176026633343068502337691,21238955092238545688883138040639561020323508387557045962481214374027157000330903683348307055954440303555332377243336172480668,173989768263812554190131352266060630272183602605833205235631077906889790135525104637470979426021826192201890349746596051551365277,95651886660056781691365564048944104367675835945231583618501006878215322748132819041287716644953818199197996412825574061444227183799642990750,95651886660056781691365564048944104367675835945231583618501006878215322748132819041508413962136179564899408834410929417414341633667332417695,4565710882740462651423747316113403495784995033469683654526618181411308605434474923009802292983664028698485896064245101249559636128,21238955110708687362271051064368340901903861443965973862703089726924839053978781992911502517657164647472605329326566623258785,128624276910164540265896841927230940761327327914147,38313243082525767351178093281168873294506148,8774372287066949567706415550532716981508357099474609224961012928596487674279213636827307451608024093489336601058322597,21238985383766180546098026671085557818868990930301428847415625005094711114082543519890564064997285565202747876982944079915174,316485093418338085545147916445166192020261245384770423733616652332983097293310702965728066400518652759588099621759150,570911791224741243513593725497485488,4762839590477077920184781203591607253496019641715760096630199443997168494277418155967987577978824131758437236708266616256548939955,21238955102089498506809755455539146066268805438503683909231034410958360651000571700985057132760085621143927030653968585959606,32453598578868994207128212440459448,8358189197844434071128024529181982838762481361605050465060092888403475342055566076962526918485849937951886780823349447,11196297258387998780161905753198096955075471699,2592645887687988288074752839185657481848719346896193692237173046573175593462390167558557987528883483708478221908510353776,2492242811782185520429393987884738992216196183357561461444869360803339992869801478959835464364740258308417609334613177281935570219963951196624,173989520277012480458001436997648882954404055291208553444658563811452055514097033020721410733237091686479215359182493323270138331,1366739494156714568176658648954740709042659,6358258295515859784132845208624382154455636436348981602201960916982331422763613924238379819893795149719925196271010184374833315545135781243250453498500503989110943361535]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 569914751121446964459093380818352897189566544769114500255359947387022904911313803499258109985970411019928504927405935412777769709632596014811019773270475910474058683575932707840351618983279448630254725726313462281999944763693219708334410296517471046208395013809920518733071135847900705509362313315688943380391801712139040377954324143610943778598958898022812262037504657715169247550046235605384974040929229961908515187334913153547317664392491523689127645646137937857446754732495014326287378940281361716681050907577178359383382175597625398698491698585980391324619034835799326642590345571585349175013521675903498720031247659302648151597328456473515929202161499392325079269354015221898987911817452053151009567572853452440735399381737686873420893380151361264618309933422363451676098422977697615056473763154262219793312183194637057862931022914756911062209314587364410920102652361429009746414206787291462881813962781019567354868760470529696888024188996730348662295850467868867271446196384823186055377222292433757091330310807474817727437009395247171611395010338245958353101095142678944370547260683210665266304912039801913316791202658437447564419096273252983757514272358023624545385616702570215422138531510939314994338511511267682521472190039174681508831019017251785444822052656072629273637264574995980320667316410383671114054500980474689594103467200396864713795413020220002749133863337662172813496833907186718681691351893995225439662086813231836970545001182969745413249163087305589775809663443432944566906856278136826976300586386573714007232062657330798934878475822762412736917554446116969557140032179572318958915174807060132789786073295137021847367832371055963065323587412731654033598473435418023336882891226664226887364889185191983199973266911558500374812802012054648795788024831532903302016503479988390064668195219828104678820674679533728748712643857924076720035686195235941419628361134008702381322832815448054091049757030150145608665040461088038519327586496310542760876614279619746687899005326104636252441963307244217753093783140999569884160830663393176995334866287570994355121537078932724385598419347098118980185302114317122086692686607287979100992319628719553929886024582795645376761782486309622946071845474790999212538794956938490664999802474080791704706730771667025535695904117728976582726950827211824126610237173519387538043262064820178447542369922667298127929641089036357216088564161286860588022026849841757990646825199739779071682490292966646396190156658882703900738896091255335914976831006133981599328895047066177053514202304341569262696638003692444851244853704506011229690839647505810288167820618651322438050646270867784081408982827155552137864491788373300390375438623174589372265556660484000385314615235144093807649800231301278914535110750746357691069967910849815320430462550785494077875907771099355809801084795173849253815596718419294696674800825399039422178082026177818928175671708110388874822376018554782888)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3644650234838800511252675734259,316485093711912632821625102439655454327236248400414269071920537911761310165028540659891197251035119235779041224141556,11676239057756800749605964741694157240882228620488991790004518674835725322774792690206660117519282764492122981569401981982105173863017212,8774372888293850757807721890239749759578636107649341745490296737485820778267005364045590105803071859407906788970965897,271180036964455537027206124799605353355,336186998797245569003088708793368965634528194508725932507495028132822925139805854044903648155374144206412363421821836,405140509640935907624577028968620289793417738232040464176404541590252938239925972614878614101422746577823962404858765,410065760415485217526111908981138241519052705640848645009898078265783653461363123941305397383283361032924790903647118,419916261964583837329181669006174144970322640458465006676885151616845083904237426594158963947004589943126447901223823,434692014288231767033786309043728000147227542684889549177365761643437229568548880573439313792586433308428933397588880,454393017386429006639925829093799807049767412320122272511339908345560090454297485879146446920028891128832247392742289,464243518935527626442995589118835710501037347137738634178326981696621520897171788532000013483750120039033904390318994,5497684389614376077782717022969864330715781584040725527768421775201469554452944271229987541110482273184335402592614067093,557335938596333602010958811064918495677150715169210537076396750301136638992720003405440614602710184142003027335580382669155222,285803329829580036330057194135986023325,368880972378460000182699468181652745119,313496052594897734124073417032530444457669057696432424847765265298830871135767191876559025516077632787891657760426872736513996490994199458,69610107143991050195969438127685012753343979763287593582720625382917122397570620375395272192959500080256710909840762973091,173989520115618166283220560972745881850380247015865795606843437181027932481059560014751235585097600658383468540367092160686828454,313497732836795882549539069075684748837677340671531605194260191201527916402459281340302486011310415520987473778266979136954738366606322604,11676239042864283797030034108323711091657236345274143519505458332156629308586072961877730554866280655185433662390868405683612550730722222,575864973458293750283901785089519782361791850754455133561447569622236785901023082766033069145930932902645157371236702306282426,11676255695807712608809272955193372115194804192533152297180298691188380403597177884281868031063336795471204116614985040363440606321683391,575864973458292547830099404886907102947726294613897117211982528560856045723786667999470248374066716886235781375877957120273345,4717485862570316544307888198138094897995472453226946690737849785948059309617878336605420765152549780609416285812842949016138394564,8412366956364476480044908209319680307744466003101940454228521791834313209491374741553221534586316696957995894310022085,319628754331142495777865345748638891186626917536802170477515552647431077115582097133799316178549937297640288331255720361508946459681205190,2592645885283025596788859668585883943828856543601600931849797050851316415896562627272120459653012131821071730933797858253,1425322150191938413534695676433257417571579023089042720407950049813548614351253783017746492956192581178087053836951871743373688810453,1425322148787144018192142835488734264118314983553972597594976076626190927489409338792146348970995982163025688416732590846203324902361,4331969211040632025349358414384777505756,1425322148787144023121001228373028304348028364482573133150608375747260139342073295774765776564920446670535760198735824154789970815989,36150370753933933695547176210792054015924084621407956951228313246569971274632689484129406584114763872708154168760700562498223652056060,177990737318853633113305513280722197757665485068721001954712095420759001329034577262241051788125344617947377987166188769055403822171549177033212931071]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1122991645216380529107439544698527420714488637917130784272184306704384853467548045291316873032802434027533592687815921833100206644794085909554119946089929997402640357519539137563759126563395758012694824945154141807132080385912253239708284467976836744820467653960094489475518556410552544245158329698257269701243411550117917771840631937232633708309709994323975758134533644471832631973078191432434540278385860478638392454728630539771753737158490157867804556775292911143652175389520881627959401299610826964362270506463174660319400343283829474592437435030317123479571862996284440632075421365040686501884282580397249188037820650981509684384364065178399738437985450550812142539110060717292102729821094470772798463942023373430970027548851120184480563316316739923910390968451493768723183442116139323450276897066486859038181819925427572975545667342890818679634139923848443972583830536736322092968352676750713658523349796547505084028798275238346840242567668993403397855139884946499444457438303922537214743213566844834672926869548444315962371642145643097502882602250712023673326053047443768220494017067394612212023509623941517491759994517969425778490648837604995441220819812793949723106440818677825380234919955382007079748426879519931815147999802230919884908373822145869178643314719637644753501080251062661177017200291161307709006082702170005302856838540285155803394035304056961196208461822585585228918151024371166506824191791374581857015838722980826093896847813956172590488590565425273210799046777178514115560682223685670048734174996396786002167600130148517208997294101268764937675624319267203002750469056062408559964978751972319274920527715735913262832869377810993152676848542180541600270215864887359699491313511299404062209639519434904137028436397120793924687200320953755738318856760106621902210213219489758181884804383047633803207190102235062700301058102866997589497085118875307534726640506536355078340986939734332819270209811607062472584622645176609513979995457132037232233038971124232446338445809529140121757387315581319012765121559606221012489668349569282010039389730318451232382025239976623456993029363867158651231978816394032036370313016367646038583822214115862938458860551082933351714626028177999202904357275575811820002692499104440043193341907959770291829943574141821753795300036857699374429983173394812576952386744253189943238505153012995507690415037601216926791022369337670863212166591043448574672102052831459708832190261166495982294846547703404684447308223545694943251548321645314212531970821936367739378999803309091028227966787131103878085306647907437633637974507982120702475177892155770409236380402433792542108648628439354313059566440726146513022221926660725182921620544589246806045805559658303650857165708602568912097785496719538857765673688276254417714708549157633883967798694115463022929270331465009023422768014599339882453003579788119776869771716050949611148636464284797099963689004263315600650800487470668546440107023609659594415788)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [362234832399535420818180432880251022339,1661573151674327888384625750244230210186057333039257841022972730079649539174742503936427850799485240633242385708152511217817425821534701630893339,3039019974359402807226503953547476147377692605972096636374746478692027393825654435750262633492066500233119234638552825841110422236447,581401317196908925803806299266553619811525835170380871170678638128944308952463835979254362137628845681209495176647859503213856,69610107143990921760046942683680362547373842846418908975081231959174193092595614707714211237810248159217736742802315914529,1425322148787144018192142835488734264118314983553972597604023548453524266875206194285169985198044756843558889357010452889310987398434,173989520115618166283220560972745881850380247015865795605959905810498379789112877528793387703967158142223680375316275264177155363,1425322148787144018192142835488734264118314983553972597594976076626202448231022037591130042177607895452699980664386441138271477148965,1425322148787144018192142835488734264118314983553972597604023327543719629934371494803687839206086476043457513070772315561925024001318,1425322148787144018192142835488734264118314983553972597604023548453522620566713972305209462244940215826218911368223225724907406077223,173989520115618166283220560972745881850380247015865799225567122186632187326105445036232533442031215928177515221042644227264195881,173989520115618166283220560972745881850380247015865795605959811442455111028741795025786770312961014560730085583488059437981216042,68014217538422167622662301924931967733541990439191433271789791012573747134529921520075961988749953441040579536058505604395,581483949193010863374993065207798336200333290559651523925367084382069235126531729205547177434668512823849682673449400851868972,173989520115618166283220560972745881850380247015865797416315660445472443169639205261410454042942042668217801796409856226029055277,173989520115618166283220560972745881850380247015865795606843369789389590909101149770358215925922008742483890180125910855147695406,71666098902970273491564255593893540737983019009093755840772742209549426773331933179719691147701606495534094935598615866671,4565710717476470450705101260358322420380463334708182423873412451219929617441770669606601245431965054229487564523337330126854663472,45037030519720968829196016211464017370753985619171854450411255898709757262021656843616769813500866027336348378765970808876337,368943354017554176648773764804313297054886589744855807590920381356666718255001079979739070938881138124654987148800721954424335666,564709653984955148680270442933713690054722691237073316099758164066443016451141420521728944962690374648108573761479945140415795,568345461813301515974508218239667811567371927168471323198615207431680377278692737798497213477087492599743344065338679945702708,1425322148787144018192142835488734264118314983553972627255845533628626312628011328179150507394245516464253217879588649058523001498933,45780718484609998503016920933000884790560940887506670822106485793393463777162507107670107675245545722789888492294122086968630,368943354017562796739891684669338548029431078267949636915560893802771347978997083827057398233985345496355052420898625143028428088,368943354047845704283759435780525139502416945940859698994693574509768341953036156369643225216606417790873855117764492075703840058,379097173728463922763660854911908502674181241871191058522905780005183214906425898641518131488960444566132856134468850859257212220,373681803232134206241046764708504042315906950708347666774525937074295282664618036096518181477038296952661388925559859508028747070,370974117953677820344754048630589969689239448930922079496562822455749692845679028434114052193351943479706787352141593711135010111,68034393828220108870673939560903247522786054083181615984574197285565058709434538810484669306464095448155900080003792088384,568345461813301515974521656708120878392635271822154733864283937304663785193861069852625131287201452789833315075830408676486465,581483949194242626988806285259161810983737362043769521908618521633964954183084105703336705613074794633204217919064000769928515,45863350480708779577885910346538425235156305039916606538567513288981892745468990043344991341312520993605259154500531014184265,173989520115618166283220560972745881850380247015865797416315727837110784741525777585028305893071481587992979628012786114298490186,1425322148787144018192142835488734264118314983553972597594976076396996821406054948308299343793125841587542874710022055358498722655563,5497684389614376077782716822688480174983799845114155268006886925129335682831980945816614394092036376220112275173726596428,36649322006409046432073762108410053951310065861234013434137768023778202599396060223622952187883418402328966280846941678005645247360333,581483949193011013681718362733525451297356832811655553446709894468808535359650558811680924360765622584304458940364716681309518,67572550599562952096308211660572504147290824931585552173670452916628172339705663453619322152557211688299019468137652399439,581483949193009811227915982530912771883291276671097537097244853409034733226673134320660065681242569170417285938788764330601809,564774613715842256052796603411786702004031723046342310647776209826551552362149125828049669296175016791666283798850810446720338,173989520115618166283220560972745881850380247015865797416315727853566633832760911597534834939053401703718525156873685485135965523,173989520115618166283220560972745881850380247015865795605959824929012070261807307527393689324828030129159118963044453433856863572,13612335871983717519485781692208816703653788975799721765731548850574568107976456438288628779606138654594207233995610973386113565359137004410602892630,21238955092238545688896576509092627845586853041240456628109497742782069842168022846576632254799947043182315132710516856827223,173989520115618166283220560972745881850380247015865799225567122186632187326129390279058562955443065100476738802036687026048314712,1425322148787144018192142835488734264118314983553972597604023548386116171478800017143664173099969185997512253897044812279131964288345,21238955092238545688869697384368393780563994997053930348671323875855218447811018297279862750048601913642026607375141618953562,581483949193011013938596932153760962939288936437472852123017071927413130636186617695889438383394500868084367280151709217828187,38268561107775733452260611864295655364472639854792165604788821385924384059421301551305275008767873526200619805870133972657782405573981,570163365727474699621643903294695354360584499584867644105872964782662870424817036738353707552615323219860847912396465822084446,86955857102542778527912106437252594349446243746160058592589580480978396291409507494717061896550487693233581842890451655011161289518728655483015562112351,21238955092238545688896576509159446701672052080334497277268762472538482821860971312823871404671116110940703563177209316355424,173989520115618166283220560972745881850380247015865795605959824929012069771363834927713370042368794913431976770971752148083256676,68034172191935254151728370491302684214958400509648219616436690076414659827249574138674980101216411720505420542721346612581,4671455213351521342193099096817745782142023630005011165154516514650797425388927990351136597825759641830512991128923215080301112678,1425322148787144018192142835488734264118314983553972597594976076626182697354980590957353767162431509473784126318177134378879654407527,368943354017571416529955692438410272334725610731025376859867576221174745210837924471352455143236927435560754103879505647941823849,570245997723575585045733422294355664206208397060704756369405823889369834775655841441631849103767409328008235334363367239429486,4671455213351531193596543633745728967397102671529342850573322372875518764939983388877347605388249243734430438265516690075174415727,173989520115618166283220560972745881850380247015865795606843369781161264187594345641215386091151589382574957930364426998171938161,1425322148787144018192142835488734264118314983553972612434457890436710121113683607544623137723228393208539671505949945873763464752498,4671455213351541045300583237448019571484689576172851196099136020022729650084799860680988321087298776913651382214600929740889107829,21238955119327876217732343392054380923810276963827166828117406182123466097104026544032004278845996859823989109154226550975874,1425322148787144018192142835488734264118314983553972597604023327543719629934371494803687839206085811429459620612835863658394883829123,570245997723573480696492731724643763328150146630959722583348403042842912924177801523719313167895262396656164965870835719056791,1425322827691866094806383929313373585197985188664338568562123007762511524084994138809110792134035925734794483447726341110082455055772,581468334658167633681614846999837205286957214261097216958699598133013292760401585203540143323619189956624868675308199866379677,368879349547960068857082329375143505311,1425322148787144018192142835488734264118314983553972597604022885818466879584676423407101394505525750691050925539935516676806479556005,1425322148787144018192142835488734264118314983553972597604022885818466876169933079356747058978855639852082502722317702984841564368295,21238955118096563524095012635527506106952148546817327987817175613775956402617669862645631573728571901311548660163701014375849,36456595354801755629410195677711265721068970,10614728651329847333342098996083550396002720321619023258991533490075946079690425480565188531478667615557174412265498222222227554747681050578909244844,1263271719267635069261887133097939809643952,86604320733780238369917070433434144646741247831474,25169053501195311285813920771131333382119327490635501404149334283375152729403164907020182358641580730679610527183865023920541598379781555,265862232723678545942227750459126427061,21238955092238545688894337038023858278463540072370422885200184098458798554826841474321322759043662735994543147384336434703808,570245997723573480696492728443500608514421506145358625595250189708487279942617096462076822019143643250043751045632731157474810,570245997723576637192810504971241228523250410949258743197528054858989495173927427389509437888248834858816560877292653186756094,4671455213351541045300583237448019571484689576172851196099136020022729650084799860680988321087298776913651382214600929740889107967]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1132448118800593910743939790594668412488293532430410213591807475133761240678588077389370020067989270103669224621896079480350531207650192251575367035436230769838763313085756566751783872247420764357509684025288006692733936980885504433404555661437941047632245386687739738347193855505882990388872902959232491839565731682866969777109890776990623248260078440990875449074871581240911928717517743635191852858747207332575158534484847135967017496372945827813720581618623187201959360511042426121775163868741148680019648187812306294514697271962493089731058181585843855448878362433074060223682595822295956439671616084317515300987414123638603995643512829249401258116346196391555301528749549142232228880163882308457088247546000413154636715509178300604046941959984401349425471119562886413000854369452466411583666397434315684281271066538390824265738930994077640772057100856049273599938850917828536683056847097945168938447028043276355518068265617864156037575987814883702975952592578435594951998548389149183727270260646742415694138814863347022436301372956456414822310980060668078082380938027376957796511606979214256088142009567770631610541391230610651432531146353638479193654762806228384731864538056025785033673640155188955240416209258787485922452993941570438349736680699781525955788191152368443133000870875624365649629062081535741738109617594588448757384011657510342912149202541138101231360978906009637752690901019411911748609255646300517165809435468840452148072144456076609175943460484026869657413596413001542274215103253416612863939380265453106915253048813971531881544663720306513009799092432422813109471403229695117684614446092160871359050585954298298149211326562074253657187181426693924021815380389459706767719913606449475152227326273401121900510676268447067689269926089520527167335422770237091952776720715337167139578260547311750286274420298221057857803543599048642660898169369346300559056994834592100671572133507191233477766006915119750747768008051955897760185420915678024369584669667100435546079331136365586531373498412254906869374338515945649680736167673270625040921394315741447482055008185947150120099311142873159032900847087723223600464308068894737654571462130523342465721652378184345770284036399209690050558608406910058370362948711839500406243650883407014576992871227178258503358646764356317541210570968655117515012103571876906822686757359261591733775649455828390179084571604224179046661670255997482978171118952909465723368873405073703617409661965317087714307802360983457965072018739709313356683038835705093864353199365604250268845800372681467752916674221744040070879488052336944983448644631856112883294888070720623857934964402312397688364239514380478992571646627447302825383030410000742613432268693042608280660639423426299734298249182349939312717096303125979611504151694308145986627267031789678773873540411016832104447731820337294480301462653317407395745053207112557229281514725726013388028130321382919180353340986753666751054923944178184446294666703865520792571674898464032466455526054323930511050513915656017872262262311478818066989962014811402920429341322216605374230624823793548072079996508178473231546999711356345031789219464600158069834472182440407756090466980682115169389540)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [173989520115618166283220560972745881850380247015865799225567122170176338234810445724363851343709067402477180954040514838549081636,1425322148787144018192142835488734264118314983553972597611260885260759635393864514934315337378423521587314473164736616473142914821728,1425322148787144018192142835488734264118314983553972597604022885818466879584676423407101394505525750691050925539935516676806479556194,8301548813937117007260373409038026393917679236403756385474917216634872117009038836708618910744452871718227253087284870,1661573151674372257192271579302419536845362743831649109834725581446740852154340982961749404491112754063354207080401288721262602832160157736218284,8497327532225452075846384889535614975011669190903881573606285299487218047061165601934083546198412296308485185914122007,8470238652965430871387943049466766240520676870155436579022070847771799113343261269638736238148178916805430629170786072,8416060894445388462471059369329068771538692228658546589853641944340961245907452605048041622047712157799321515684114201,24759369368469632155556748059111190348396499469603107590035037726085789568155079987978366555328989007406312646902441049509810006934007597,24759369368467896853354536754203523779369849730928806327772745594600862436164766852645742542220417149550744418042055694904719882078760751,173989520115618166283440754762486807311047500113841820697473005497352184245792000864070987153420523978872230822800799862175674160,11676239057756800749605964741914351027889624720818361541764149680091365562026848770120342070318995047265957275216985804058817312401239917,11676255695807712608809272955193372115194804192533152297180298691188393890152932011875941973260964134313922821147067399472040309849960313,3528931746771080375595284173745635943346983922479177660816112926998847920994478120327726824145378379060827674865494155689820071152056431984258637624802134830973,6302373031907548525659477733059823707681165844447483080581,1425322150522446220405853146229686716516081858589259672802907235327469594714696513426843256108543709978593634655730791248492281048971,1425322148787144018192142835488734264118314983553972597604023327543719629934788333590803360975557951456994164281346104470710440275852,11676239057079879437564748973913598065837601990732305374458925194755417000053733929111981256865003387350819055654237513533536784194056180,435106091055129321194608237879165926572170262514502354307581054610319360322014504223071080894908881016823996797387048813677039883125896126254562093795564433829732385748745826303]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 877981949935415400514957303817427606476161828625577328574440488683195198041402603422582315522720889572972816189628359596061422720321115977118783767091783496570363744929009947794180452259541644662534067057330109155935730369572041746471078294175986835366434310097931036580840492875892500602136420136464475383007275680944562144850871982222931897164103500850573476016752306269151098312932265579053803915283436068725020179349575998844767979340006149612649801801310955149790319559978406454645419401428607425225056899574874446766092708826890284390757999395194351808367004552956108772345425092465147138040603322097385949153579516514091108017546709535313156258953583324043235161100800342922476854323103224871911149952890849627621006986064115081841646214310608244311618685208287076292120858995274975999080478379813678208622557638711720875644423594094569071350862495937241344484271279209475658018881323231150498767813234442303013460128428121862961912569558716745812096435667760241019375420712440368690423335492969311718296682352730409273683798832501607010539689341286264223320778667172485863570323401814254472701048952415707952794943529066332977343029627702513632703040956520827201739753241610709162454685173106432028360516923791058635277314582143557202431711252495226261345749052998766323540450963783227187305610689292428770306248450601864478409506374323293714529728577198444655150314843654408369922207849903926653051662658412653635473692617085332049626862401227354189333011907303003335484080223742960447380255810118984608971058435031722866481305172055580095498369485818768111679873028277372739639967570077844168317420884671801514932709923820428671403391787490812006583310326913862863170893967483656289241848272951072807142348525661158933050500917036920265046226285651953523157647299689425696780941961537279274012127605026514205972575573439006315371744731651681113504046514908488162940964534087199357097319474909335928511965629492486400332391179174025611425761290035252690989907553827268107081326747840244224504225267149109030374686360919018392651971966814781732030691700945955640887490033943470779828683132893747793014736268848591059775011102942254329619449960329261793442526993373391434246297849981719940470249903897296237613577744569801445841426677605156107310846179183665141609632741365650080724604619409408335261390675816580821925150323535392649541333178298991830232912353766011253014814850598080202113945874023087129587564094426645546426663667834870296278203120974774374145809990184208722396981665031031405693261858413747616020678382369534131892158351761163971795091556665106740492266523895911089209621935492753645379799126531051161112444281996734823262445989375948783894768515303098264686902045559193382810080746270407421050265905691917367726447448514642446819157113311106276222871786736562708411846059334013231771414307111815569650821)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2592645885283025596785851731539171804793324983054723768109881397522312216963460641201606454652956058112568688188776886354,557272774336064851942061390797030885094876308715595141368157793074974731766057500800108368205949400339187011428268053488578662,2592645885283025596791046719029281307990814836084525846930703281869287522453350561061944563592567053780889103741309005927,68258460723429787190435564823480431347326138635950551168485390916460050990378631884878551352472463351512486605180400414825,2592645885283025596785851764934339600820889881339622383893226969800085062722819534131158001014767617402571031834559361214,2592645885283025596785851731490282443916577405190130155144777828772401939159253462886694784154985569906363623416247988446,316485093418338085545147916441684868642151281193702371832355869688927178305873121028689833954416034404511715917148393,21238955092238545688869697384368393780563994997053930127545836375371483912959793587233569973644252347509852276762757503758816,95651750239144212865471802317125288879993612976220568950206735336805841990115611256120016404834416910787713629452750038976440947466897043966,557272774336064851942061390797030885094876308715595141368157793078590440550117473997917659329817639480319639563503333583991295]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 82897388789527015284808893282922187168820657770845124835095787381103700443354980317137003251726396963445766549239780527044886548762613360446242449065407255183317976519652863247422708341685858406001758719548721146459848154179622688328017627233310764508821304824941638611221940030420992446685583090026498299563139185837517318938592103662698253686120200630290628170647244783191496477879511791006154205384083136512172118593121614168513086217851046517936753191574624813613212067021415454652595351992129467915241241905295841898720517929239915893391731824007856966117054438486629364796498328211515774965943470358017996100753826041407661488509496385831308823201457679489378652058274154318975617556939049541666654821993354210104030112434614096090280653066268957989545203290294388581418214060548800937559360212272581201870266550701867193201249238139739243603675502658381958345334965747672346792050137926030828937548704455036320061005451982756142393628497295339487450930380507070146173450611614868226056941949509280807939993071959137794373819466616244140835817494591903367494055165113274922184370747183409105843175550747959236056614140970670896539291300352119052026889522502086481019676438851262388040756561806502967218841062844874675780358325901774186324627139382201576160972298194029234944968941491841151210347776301462800559467312537411387776918457607659852543541005230819571625065462055048261305045703441413117174421763459788217566552990189763772278528290370321429943637220327394497010797490761325531604887744361378210849225347338998736975891220066869049428724691322052596453705380007130442732188911086437486123385273024447426828942248971640085299118376171589645919493450620816403078515870717846456174798403990865605997091415845103873703213178547067784574842876066972300268897054037793185222322296129058460131393911163522951962069836007518215249913271420674800170349157491222485077529157340813208635944348709575090697792235752357829000957889789870722685976137435933319712464038427438706770667393580959517213077314684132655891369657143793866590164068652836934398596211887585843011664883768829949774813412760216922782550158869254635759693484695681111907491708195123783355343072072871120005652072412096745932426392671923787904247834271935025651769406181569118765001926356720475278074529391757445331342987423963537494077054853853422089925897096083289769414046417672917098111437079813744948255528899603281302551614991714262874688821701326494355004022744751134749661552029521787542915760616411738530375668254066184091141674154953869036309001922783819556187561617948071207801565526880573948720187550643469315247385276700693849463419422412543235203370011789106772299588321461852274389344658902070454937345533387566004947728438366839770421837283565569634538342291112336765090897790719177217841795770122726876647372491568926730128341562374377756919814044962397771603303336868)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [38633434255168223333147939018760359941668857567590621561150027851611276720276016275689168387207645780818379518499]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 36 s17 12800 (Replay.Compact.unpack 36 12800 6973569856314706455273304603795243499579766148359748413468989519613678359895414174264329109906281283533618897579421280216259177705636073789335130532625046725845666360075009484852783562828043528)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 235202681505938093380504814702440844530284376398260305451258067732951493247592 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 12835
  rw [show get s18 12835 = 235202681505938093380504814702440844530284376398260305451258067732951493247592 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 235202681505938093380504814702440844530284376398260305451258067732951493247592)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b28 : f 28 = true)
    (b29 : f 29 = false)
    (b32 : f 32 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b67 : f 67 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b128 : f 128 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 235202681505938093380504814702440844530284376398260305451258067732951493247592 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (235202681505938093380504814702440844530284376398260305451258067732951493247592 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=45 ∨ z.val=53 ∨ z.val=57 ∨ z.val=58 ∨ z.val=64 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=134 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=257 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b22,b26,b28,b29,b32,b49,b51,b61,b64,b65,b67,b76,b77,b78,b86,b90,b102,b112,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have b28 : plus l z d 28 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 28 = true ↔ (∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 27 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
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
  have b125 : plus l z d 125 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 1) (portPin (p:=z) (d:=d) (t:=l) hp 60 1 ins (by decide))
  have b128 : plus l z d 128 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b22 b26 b28 b29 b32 b49 b51 b61 b64 b65 b67 b76 b77 b78 b86 b90 b102 b112 b113 b125 b128
