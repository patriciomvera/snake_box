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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4522433) (leaf 4440547))) (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 466329117457) (leaf 85214231748627))) (.fork (leaf 16084282273381965851) (.fork (leaf 128108474212521) (leaf 56007327))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)) (by decide +kernel)),⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))) (.fork (leaf 68723570810925) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 141304224768221) (.fork (leaf 62129454243881) (leaf 52615184480))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 130306960629837) (leaf 1228109365533442170262822191216))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 136903762043033) (leaf 16404059292234702979))) (.fork (leaf 86322065858587) (.fork (leaf 54516201) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 65427854876711)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 41206341687) (leaf 434381398715))) (.fork (leaf 4292977) (.fork (leaf 141304358904001) (leaf 4522455)))) (.fork (.fork (leaf 59930162339885) (.fork (leaf 141303956250857) (leaf 56318661))) (.fork (.fork (leaf 103915996946589) (leaf 113811198713999)) (.fork (leaf 124806583574659) (leaf 475457037097))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528037642281) (.fork (leaf 54225993848) (leaf 135804115935383))) (.fork (leaf 55794309) (.fork (leaf 43433863667727) (leaf 4407735)))) (.fork (.fork (leaf 43219853397) (.fork (leaf 4489677) (leaf 138005018599635))) (.fork (.fork (leaf 106113677893777) (leaf 1074605100974805312646807699506)) (.fork (leaf 38118957065) (leaf 4473219))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 17 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 34636831121435) (.fork (leaf 4538825) (leaf 120409073868827))) (.fork (leaf 56728311) (.fork (leaf 4399639) (leaf 125909316427875)))) (.fork (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 58384713))) (.fork (.fork (leaf 139105066770555) (leaf 124807926014083)) (.fork (leaf 85222285795459) (leaf 452503003883))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 22 8 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 12 4 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99516876496949) (.fork (leaf 601) (leaf 911196409186092210184163819568))) (.fork (leaf 4489629) (.fork (leaf 467537224469) (leaf 1163737994057491022557568614486)))) (.fork (.fork (leaf 460020114175) (.fork (leaf 673) (leaf 54139323))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 140204444672183)) (.fork (leaf 4506029) (leaf 1005271996146404660473263865878))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 19 38 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455724622579) (.fork (leaf 25840603766799) (leaf 42817151055))) (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 470893077275)))) (.fork (.fork (leaf 132503030833321) (.fork (leaf 67626072629275) (leaf 4424193))) (.fork (.fork (leaf 136903762026649) (leaf 107213323526147)) (.fork (leaf 69826438094895) (leaf 141304358510783))))) :=
  ⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 5 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 54696447) (leaf 132505178579145))) (.fork (leaf 4358521) (.fork (leaf 4489723) (leaf 4374829)))) (.fork (.fork (leaf 4325757) (.fork (leaf 51809779796) (leaf 4588005))) (.fork (leaf 55450203) (.fork (leaf 435992208065) (leaf 114912723574861))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 7 (by decide)),⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57285435) (.fork (leaf 141304224686273) (leaf 62125695672337))) (.fork (leaf 62129454063689) (.fork (leaf 4456857) (leaf 56367819)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 4587983))) (.fork (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942)) (.fork (leaf 476933612333) (leaf 15976165094388424707))))) :=
  ⟨⟨⟨(monoC true 25 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 11 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 43756789853) (leaf 94018647187587))) (.fork (leaf 53926305) (.fork (leaf 139104664330421) (leaf 4571523)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)) (.fork (leaf 4374827) (leaf 1049843277505555235159850156072))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 7 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571561) (.fork (leaf 139105067229307) (leaf 4571585))) (.fork (leaf 49796268086) (.fork (leaf 4538769) (leaf 40132468775)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 112706183635021) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 136905372803241) (leaf 136901614280873)) (.fork (leaf 871577491081897872010833952800) (leaf 44964896879))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 4588021) (leaf 4440533))) (.fork (leaf 55614063) (.fork (leaf 42682916941) (leaf 31339772813353)))) (.fork (.fork (leaf 53565813) (.fork (leaf 1138976170883397857448144502860) (leaf 57465681))) (.fork (.fork (leaf 132503030849709) (leaf 67626206978075)) (.fork (leaf 1267728283084220674326203465856) (leaf 107211712913411))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 16 6 (by decide)),⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 5 2 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 16480603444543774819) (leaf 130307497500845))) (.fork (leaf 120407060602907) (.fork (leaf 56548065) (leaf 54663675)))) (.fork (.fork (leaf 4276601) (.fork (leaf 1044890912811712427400822308902) (leaf 72022507954179))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 51407077454) (leaf 453979579121))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 21 8 (by decide)),(monoC true 11 3 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42334217707533) (.fork (leaf 4571573) (leaf 53205321))) (.fork (leaf 4358513) (.fork (leaf 62125695672361) (leaf 4473321)))) (.fork (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 461496689413) (leaf 106115691372719))) (.fork (.fork (leaf 42686259806) (leaf 444985893593)) (.fork (leaf 44535388905489) (leaf 100617059377319))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58203051) (.fork (leaf 141304358985951) (leaf 457201197817))) (.fork (leaf 4522423) (.fork (leaf 647) (leaf 4587981)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 106113677861009) (leaf 57662313))) (.fork (.fork (leaf 4473267) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 464852542219))))) :=
  ⟨⟨⟨(monoC true 30 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127008828317795) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 4555179) (leaf 140204578660475)))) (.fork (.fork (leaf 95115071037453) (.fork (leaf 117111747322053) (leaf 61029808365639))) (.fork (leaf 50601672770) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332689936415) (.fork (leaf 4972718) (leaf 53008689))) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4571549) (leaf 57105189)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (.fork (leaf 4325729) (leaf 45636067449)) (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 53332690018391))) (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 128106594902153)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 4588017) (leaf 88521223381137))) (.fork (.fork (leaf 57613155) (leaf 22541129293829)) (.fork (leaf 132503030833297) (leaf 4522497))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 29 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4456905) (leaf 464449839883))) (.fork (leaf 129207986053219) (.fork (leaf 448207512287) (leaf 137997098901619)))) (.fork (.fork (leaf 4588027) (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138))) (.fork (.fork (leaf 110511187435657) (leaf 437334549187)) (.fork (leaf 121509793800269) (leaf 68727597867061))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506031) (.fork (leaf 141303956250817) (leaf 69826572574823))) (.fork (leaf 16516663028424859803) (.fork (leaf 4260169) (leaf 138004481728715)))) (.fork (.fork (leaf 124801482776611) (.fork (leaf 62127843385361) (leaf 58399683))) (.fork (.fork (leaf 96218744217647) (leaf 747768376060085868192602570766)) (.fork (leaf 132506789388457) (leaf 136901614297269))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 655) (.fork (leaf 112711552868493) (leaf 53959077))) (.fork (leaf 473577759523) (.fork (leaf 583) (leaf 101716972740661)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 56908557) (leaf 4424129))) (.fork (.fork (leaf 48856629288) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩,⟨(incC true 28 56 8 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 58384761))) (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4243835)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4506001) (leaf 101716973494325))) (.fork (.fork (leaf 593) (leaf 121506572230797)) (.fork (leaf 105015105871919) (leaf 4432411))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85214231748619) (.fork (leaf 16079778123998781467) (leaf 136905372803273))) (.fork (leaf 101716973658265) (.fork (leaf 871577492225609516479488393248) (leaf 665)))) (.fork (.fork (leaf 473846227747) (.fork (leaf 72022508199939) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4424149) (leaf 69827243729007)) (.fork (leaf 66527500755017) (leaf 52883652708))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 28 56 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [17, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 437603017411))) (.fork (leaf 68727329169461) (.fork (leaf 57449295) (leaf 106114751783085)))) (.fork (.fork (leaf 80823433846787) (.fork (leaf 69826572574767) (leaf 132507057627309))) (.fork (.fork (leaf 86322065793051) (leaf 56531679)) (.fork (leaf 72019286728707) (leaf 138004481663099))))) :=
  ⟨⟨⟨(incC true 16 32 5 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 55401045) (leaf 24740152582149))) (.fork (leaf 4522421) (.fork (leaf 615) (leaf 139103053652125)))) (.fork (.fork (leaf 4309361) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (.fork (leaf 139100905971885) (leaf 124801482793059)) (.fork (leaf 5014110) (leaf 54303183))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 99517413531813))) (.fork (leaf 58186665) (.fork (leaf 105015105904807) (leaf 141304358985975)))) (.fork (.fork (leaf 4325759) (.fork (leaf 62129453998121) (leaf 54494462076))) (.fork (.fork (leaf 4407703) (leaf 457066963705)) (.fork (leaf 4456887) (leaf 645))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 30 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53778831) (.fork (leaf 4506061) (leaf 827006209981051255601953816590))) (.fork (leaf 138005018599603) (.fork (leaf 57645927) (leaf 40134925950981)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 52229017165851))) (.fork (.fork (leaf 464718308107) (leaf 54876693)) (.fork (leaf 132505178546321) (leaf 137997233119347))))) :=
  ⟨⟨⟨(monoC true 6 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 8 (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384717) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (leaf 55253571) (.fork (leaf 53332690001951) (leaf 40669405231)))) (.fork (.fork (leaf 52822711) (.fork (leaf 911196408632676376074215096368) (leaf 4522397))) (.fork (.fork (leaf 57088803) (leaf 105015105675311)) (.fork (leaf 67627146567723) (leaf 16408510665058967587))))) :=
  ⟨⟨⟨(endC h 37 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 14 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56171187) (.fork (leaf 45501833335) (leaf 443509318355))) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 53331750412361) (leaf 58006419)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4587989) (leaf 43432789811215))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 53332690018385)) (.fork (leaf 639) (leaf 1138976170883411369896697167948))))) :=
  ⟨⟨⟨(monoC true 19 7 (by decide)),⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 106114751766673) (leaf 53332555767885))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 136904835801289) (leaf 16480616639220310139)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 448073278175) (leaf 114912724066449))) (.fork (.fork (leaf 141303956283625) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),⟨(incC true 11 22 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51944013910) (.fork (leaf 454248047345) (leaf 130306960629957))) (.fork (leaf 822024830477183337389646970892) (.fork (leaf 138004616012003) (leaf 4473241)))) (.fork (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (.fork (leaf 114912858317001) (leaf 62128917192777)) (.fork (leaf 58383297) (leaf 15971660945005240323))))) :=
  ⟨⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),⟨(incC true 15 31 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 20 41 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 55958169) (leaf 101717107974313))) (.fork (leaf 653) (.fork (leaf 4456927) (leaf 111610833232003)))) (.fork (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 4596271))) (.fork (leaf 52231030431771) (.fork (leaf 56892171) (leaf 42336097181701))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954)))) (.fork (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 4571537)) (.fork (leaf 452368769771) (leaf 599))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 4 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 4424093) (leaf 96218475782191))) (.fork (leaf 53332287332425) (.fork (leaf 4210991) (leaf 85218258313243)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 671)) (.fork (leaf 54122937) (leaf 53331750412365))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 139105067180253))) (.fork (leaf 4473301) (.fork (leaf 118211393167559) (leaf 455590388467)))) (.fork (.fork (leaf 5218380) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040))))) :=
  ⟨⟨⟨(incC true 28 56 11 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826438291503) (.fork (leaf 16476099295160590435) (leaf 139104127393965))) (.fork (leaf 125909315919971) (.fork (leaf 54680061) (leaf 4301323)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4268551) (leaf 56630151028807))) (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 121510062301261) (leaf 4391281))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57269049) (.fork (leaf 141304224751809) (leaf 812149115899509319876720771140))) (.fork (leaf 4506089) (.fork (leaf 56351433) (leaf 5218911)))) (.fork (.fork (leaf 54335955) (.fork (leaf 4506063) (leaf 62128917192781))) (.fork (.fork (leaf 476799378221) (leaf 141304358985919)) (.fork (leaf 4522391) (leaf 55827081))))) :=
  ⟨⟨⟨(monoC true 25 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 20 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 9 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43488321625) (.fork (leaf 85221614641283) (leaf 69826975162423))) (.fork (leaf 136905641074869) (.fork (leaf 472369652513) (leaf 38655893521)))) (.fork (.fork (leaf 4538755) (.fork (leaf 132507191861423) (leaf 127008828055651))) (.fork (.fork (leaf 55024167) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))))) :=
  ⟨⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),⟨(incC true 27 55 10 (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 117110136316053) (leaf 452771472107))) (.fork (leaf 4424117) (.fork (leaf 69825498701855) (leaf 139103053717709)))) (.fork (.fork (leaf 4227441) (.fork (leaf 467805692693) (leaf 66526963769417))) (.fork (.fork (leaf 141304358969537) (leaf 26941189365777)) (.fork (leaf 62129722466349) (leaf 15935667331822084195))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1208304440598833875863278518376) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))) (.fork (leaf 4342113) (.fork (leaf 681) (leaf 96217938927759)))) (.fork (.fork (leaf 62128917192783) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 66524279119913))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53746059) (.fork (leaf 54428711542787) (leaf 4424141))) (.fork (leaf 138005152948451) (.fork (leaf 106113677893785) (leaf 40133315338245)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 4555265) (leaf 136903761928345))) (.fork (.fork (leaf 4440451) (leaf 4473289)) (.fork (leaf 102814740209691) (leaf 56711925))))) :=
  ⟨⟨⟨(monoC true 6 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 47245819920) (.fork (leaf 133606032564323) (leaf 132505178579089))) (.fork (leaf 137997098901611) (.fork (leaf 4506023) (leaf 141304224768245)))) (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 66528037642343) (leaf 105015642742935))) (.fork (.fork (leaf 42414448713) (leaf 110512261177481)) (.fork (leaf 62129856897103) (leaf 16512158879041675419))))) :=
  ⟨⟨⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 56498907) (leaf 140200551833775))) (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 54483429)))) (.fork (.fork (leaf 114912858316945) (.fork (leaf 62128917192721) (leaf 4522487))) (.fork (.fork (leaf 478410187567) (leaf 37933755179011)) (.fork (leaf 136904835899593) (leaf 55990941))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115288703145) (.fork (leaf 871577492225609515379708264480) (leaf 112711552966797))) (.fork (leaf 57826173) (.fork (leaf 134702322065461) (leaf 4587979)))) (.fork (.fork (leaf 121506840682651) (.fork (leaf 466194883345) (leaf 4456897))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)) (.fork (leaf 451160662759) (leaf 139105066262651))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 28 9 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel)),⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765))) (.fork (leaf 470624609051) (.fork (leaf 97318524526737) (leaf 1267728283084220669928156954752)))) (.fork (.fork (leaf 89619526868995) (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463))) (.fork (.fork (leaf 139104127590573) (leaf 102814874558491)) (.fork (leaf 463107498759) (leaf 4342033))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨(incC true 26 52 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 58384657) (leaf 72020360470531))) (.fork (leaf 138004481400955) (.fork (leaf 4440549) (leaf 55417431)))) (.fork (.fork (leaf 69825364353055) (.fork (leaf 53188935) (leaf 130306960662733))) (.fork (.fork (leaf 4334095) (leaf 57252663)) (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel)),⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 4456937) (leaf 56335047))) (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569)))) (.fork (.fork (leaf 4456911) (.fork (leaf 62127843418185) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 96218744414351)) (.fork (leaf 141304358985967) (leaf 54628696190))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506789404873) (.fork (leaf 4456855) (leaf 55810695))) (.fork (leaf 53332555800609) (.fork (leaf 43354087511) (leaf 1183547452611514839356069363806)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 4538829) (leaf 139104933028021))) (.fork (leaf 472235418401) (.fork (leaf 99513654517813) (leaf 4505987))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)) (by decide +kernel)),⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 27 55 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 140203907735759) (leaf 133606166782051))) (.fork (leaf 54893079) (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)))) (.fork (.fork (leaf 58384719) (.fork (leaf 4506027) (leaf 140204578791547))) (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 50467438656) (leaf 452637237995))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 12 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 38 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702322327605) (.fork (leaf 4972590) (leaf 53328528793617))) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 4538781) (leaf 467671458581)))) (.fork (.fork (leaf 131404458745903) (.fork (leaf 141304358969585) (leaf 26941189365801))) (.fork (.fork (leaf 62129722662957) (leaf 16404006515675783203)) (.fork (leaf 460154348287) (leaf 138001528610971))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩,⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 679) (.fork (leaf 1143923699357457876775989264462) (leaf 62127843434569))) (.fork (leaf 4571565) (.fork (leaf 4465183) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 119310501748873)) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),⟨(incC true 16 32 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132504104607917) (.fork (leaf 68725987057749) (leaf 4407683))) (.fork (leaf 4424137) (.fork (leaf 16476112489837125755) (leaf 102814740275227)))) (.fork (.fork (leaf 137997233135739) (.fork (leaf 141303956283609) (leaf 4555259))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 4391293)) (.fork (leaf 92919001391241) (leaf 53385567))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332555735117) (.fork (leaf 4522393) (leaf 124801482776643))) (.fork (leaf 53331750363153) (.fork (leaf 478275953455) (leaf 132506789388489)))) (.fork (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 43891023967))) (.fork (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852)) (.fork (leaf 57809787) (leaf 39058595863))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 18 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140203773255855) (.fork (leaf 88521223397525) (leaf 466060649233))) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 451026428647) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 4407723) (leaf 139105067032699)) (.fork (leaf 124807791796355) (leaf 50064736314))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 13 26 5 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588003) (.fork (leaf 85222151577731) (leaf 40266702889))) (.fork (leaf 130306960629963) (.fork (leaf 911196409186092210183895384112) (leaf 4440477)))) (.fork (.fork (leaf 57072417) (.fork (leaf 66526963769429) (leaf 136904835670185))) (.fork (.fork (leaf 88520954912905) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 443375084243))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204444672215) (.fork (leaf 57990033) (leaf 4489645))) (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 66524279136309)))) (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 97318390276241) (leaf 1267728283084220674327277469824))) (.fork (.fork (leaf 119311307448473) (leaf 107212249784323)) (.fork (leaf 127008827564131) (leaf 46574649350))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel)),⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 447939044063) (.fork (leaf 4325753) (leaf 4440571))) (.fork (leaf 454113813233) (.fork (leaf 42334217674757) (leaf 130306155323469)))) (.fork (.fork (leaf 4424089) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 445120127705) (leaf 53331750395921)) (.fork (leaf 58219437) (leaf 105015105904783))))) :=
  ⟨⟨⟨(incC true 11 22 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 15 31 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 457335431929) (.fork (leaf 649) (leaf 139104664461493))) (.fork (leaf 577) (.fork (leaf 4563499) (leaf 56875785)))) (.fork (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928)) (.fork (leaf 58384737) (leaf 138005018534011))))) :=
  ⟨⟨⟨(incC true 17 35 8 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318389293101) (.fork (leaf 65427854876743) (leaf 117110136348821))) (.fork (leaf 4440501) (.fork (leaf 121510330736797) (leaf 4260209)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 86322064891931) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 69823216607263) (leaf 113810124972175))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528440164409) (.fork (leaf 53331750412305) (leaf 124806046703747))) (.fork (leaf 58039191) (.fork (leaf 66528037642313) (leaf 119311441272983)))) (.fork (.fork (leaf 53762445) (.fork (leaf 4440525) (leaf 69827109511223))) (.fork (.fork (leaf 138005287166179) (leaf 57629541)) (.fork (leaf 99509896421429) (leaf 4465183))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 29 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 6 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 18144022454287) (.fork (leaf 4506057) (leaf 464584073995))) (.fork (leaf 47380054034) (.fork (leaf 125909316690019) (leaf 54843921)))) (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 137997098901595) (leaf 130304812884013))) (.fork (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876)) (.fork (leaf 62129454243913) (leaf 633))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110512261243017) (.fork (leaf 437468783299) (leaf 57432909))) (.fork (leaf 99517815234611) (.fork (leaf 119311441666201) (leaf 1129071441495734758279226654792)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 87421711769627))) (.fork (.fork (leaf 56515293) (leaf 54499815)) (.fork (leaf 7129) (leaf 105015105872015))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),⟨(incC true 4 8 3 (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 6 (by decide)),(monoC true 10 4 (by decide))⟩,⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 106115288703129) (leaf 871577492225609516479219892256))) (.fork (leaf 4473333) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 49259331630))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel)),⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4522433) (leaf 4440547))) (.fork (leaf 4489617) (.fork (leaf 39729766433) (leaf 138003676356763)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 466329117457) (leaf 85214231748627))) (.fork (leaf 16084282273381965851) (.fork (leaf 128108474212521) (leaf 56007327))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))) (.fork (leaf 68723570810925) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 141304224768221) (.fork (leaf 62129454243881) (leaf 52615184480))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 130306960629837) (leaf 1228109365533442170262822191216)))))) (.fork (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 136903762043033) (leaf 16404059292234702979))) (.fork (leaf 86322065858587) (.fork (leaf 54516201) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 65427854876711)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 41206341687) (leaf 434381398715))) (.fork (leaf 4292977) (.fork (leaf 141304358904001) (leaf 4522455)))) (.fork (.fork (leaf 59930162339885) (.fork (leaf 141303956250857) (leaf 56318661))) (.fork (.fork (leaf 103915996946589) (leaf 113811198713999)) (.fork (leaf 124806583574659) (leaf 475457037097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528037642281) (.fork (leaf 54225993848) (leaf 135804115935383))) (.fork (leaf 55794309) (.fork (leaf 43433863667727) (leaf 4407735)))) (.fork (.fork (leaf 43219853397) (.fork (leaf 4489677) (leaf 138005018599635))) (.fork (.fork (leaf 106113677893777) (leaf 1074605100974805312646807699506)) (.fork (leaf 38118957065) (leaf 4473219))))) (.fork (.fork (.fork (leaf 34636831121435) (.fork (leaf 4538825) (leaf 120409073868827))) (.fork (leaf 56728311) (.fork (leaf 4399639) (leaf 125909316427875)))) (.fork (.fork (leaf 54860307) (.fork (leaf 95119231787051) (leaf 58384713))) (.fork (.fork (leaf 139105066770555) (leaf 124807926014083)) (.fork (leaf 85222285795459) (leaf 452503003883)))))) (.fork (.fork (.fork (.fork (leaf 99516876496949) (.fork (leaf 601) (leaf 911196409186092210184163819568))) (.fork (leaf 4489629) (.fork (leaf 467537224469) (leaf 1163737994057491022557568614486)))) (.fork (.fork (leaf 460020114175) (.fork (leaf 673) (leaf 54139323))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 140204444672183)) (.fork (leaf 4506029) (leaf 1005271996146404660473263865878))))) (.fork (.fork (.fork (leaf 455724622579) (.fork (leaf 25840603766799) (leaf 42817151055))) (.fork (leaf 53598585) (.fork (leaf 1138971334737397541162416439372) (leaf 470893077275)))) (.fork (.fork (leaf 132503030833321) (.fork (leaf 67626072629275) (leaf 4424193))) (.fork (.fork (leaf 136903762026649) (leaf 107213323526147)) (.fork (leaf 69826438094895) (leaf 141304358510783)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 54696447) (leaf 132505178579145))) (.fork (leaf 4358521) (.fork (leaf 4489723) (leaf 4374829)))) (.fork (.fork (leaf 4325757) (.fork (leaf 51809779796) (leaf 4588005))) (.fork (leaf 55450203) (.fork (leaf 435992208065) (leaf 114912723574861))))) (.fork (.fork (.fork (leaf 57285435) (.fork (leaf 141304224686273) (leaf 62125695672337))) (.fork (leaf 62129454063689) (.fork (leaf 4456857) (leaf 56367819)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 4587983))) (.fork (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942)) (.fork (leaf 476933612333) (leaf 15976165094388424707)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 43756789853) (leaf 94018647187587))) (.fork (leaf 53926305) (.fork (leaf 139104664330421) (leaf 4571523)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)) (.fork (leaf 4374827) (leaf 1049843277505555235159850156072))))) (.fork (.fork (.fork (leaf 4571561) (.fork (leaf 139105067229307) (leaf 4571585))) (.fork (leaf 49796268086) (.fork (leaf 4538769) (leaf 40132468775)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 112706183635021) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 136905372803241) (leaf 136901614280873)) (.fork (leaf 871577491081897872010833952800) (leaf 44964896879))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 4588021) (leaf 4440533))) (.fork (leaf 55614063) (.fork (leaf 42682916941) (leaf 31339772813353)))) (.fork (.fork (leaf 53565813) (.fork (leaf 1138976170883397857448144502860) (leaf 57465681))) (.fork (.fork (leaf 132503030849709) (leaf 67626206978075)) (.fork (leaf 1267728283084220674326203465856) (leaf 107211712913411))))) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 16480603444543774819) (leaf 130307497500845))) (.fork (leaf 120407060602907) (.fork (leaf 56548065) (leaf 54663675)))) (.fork (.fork (leaf 4276601) (.fork (leaf 1044890912811712427400822308902) (leaf 72022507954179))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 51407077454) (leaf 453979579121)))))) (.fork (.fork (.fork (.fork (leaf 42334217707533) (.fork (leaf 4571573) (leaf 53205321))) (.fork (leaf 4358513) (.fork (leaf 62125695672361) (leaf 4473321)))) (.fork (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 461496689413) (leaf 106115691372719))) (.fork (.fork (leaf 42686259806) (leaf 444985893593)) (.fork (leaf 44535388905489) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 58203051) (.fork (leaf 141304358985951) (leaf 457201197817))) (.fork (leaf 4522423) (.fork (leaf 647) (leaf 4587981)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 106113677861009) (leaf 57662313))) (.fork (.fork (leaf 4473267) (leaf 4530727)) (.fork (leaf 140203907735727) (leaf 464852542219))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008828317795) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 4555179) (leaf 140204578660475)))) (.fork (.fork (leaf 95115071037453) (.fork (leaf 117111747322053) (leaf 61029808365639))) (.fork (leaf 50601672770) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100))))) (.fork (.fork (.fork (leaf 53332689936415) (.fork (leaf 4972718) (leaf 53008689))) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4571549) (leaf 57105189)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (.fork (leaf 4325729) (leaf 45636067449)) (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 53332690018391))) (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 128106594902153)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 4588017) (leaf 88521223381137))) (.fork (.fork (leaf 57613155) (leaf 22541129293829)) (.fork (leaf 132503030833297) (leaf 4522497))))) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 4456905) (leaf 464449839883))) (.fork (leaf 129207986053219) (.fork (leaf 448207512287) (leaf 137997098901619)))) (.fork (.fork (leaf 4588027) (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138))) (.fork (.fork (leaf 110511187435657) (leaf 437334549187)) (.fork (leaf 121509793800269) (leaf 68727597867061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506031) (.fork (leaf 141303956250817) (leaf 69826572574823))) (.fork (leaf 16516663028424859803) (.fork (leaf 4260169) (leaf 138004481728715)))) (.fork (.fork (leaf 124801482776611) (.fork (leaf 62127843385361) (leaf 58399683))) (.fork (.fork (leaf 96218744217647) (leaf 747768376060085868192602570766)) (.fork (leaf 132506789388457) (leaf 136901614297269))))) (.fork (.fork (.fork (leaf 655) (.fork (leaf 112711552868493) (leaf 53959077))) (.fork (leaf 473577759523) (.fork (leaf 583) (leaf 101716972740661)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 56908557) (leaf 4424129))) (.fork (.fork (leaf 48856629288) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 58384761))) (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4243835)))) (.fork (.fork (leaf 4555201) (.fork (leaf 4506001) (leaf 101716973494325))) (.fork (.fork (leaf 593) (leaf 121506572230797)) (.fork (leaf 105015105871919) (leaf 4432411))))) (.fork (.fork (.fork (leaf 85214231748619) (.fork (leaf 16079778123998781467) (leaf 136905372803273))) (.fork (leaf 101716973658265) (.fork (leaf 871577492225609516479488393248) (leaf 665)))) (.fork (.fork (leaf 473846227747) (.fork (leaf 72022508199939) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4424149) (leaf 69827243729007)) (.fork (leaf 66527500755017) (leaf 52883652708)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 437603017411))) (.fork (leaf 68727329169461) (.fork (leaf 57449295) (leaf 106114751783085)))) (.fork (.fork (leaf 80823433846787) (.fork (leaf 69826572574767) (leaf 132507057627309))) (.fork (.fork (leaf 86322065793051) (leaf 56531679)) (.fork (leaf 72019286728707) (leaf 138004481663099))))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 55401045) (leaf 24740152582149))) (.fork (leaf 4522421) (.fork (leaf 615) (leaf 139103053652125)))) (.fork (.fork (leaf 4309361) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (.fork (leaf 139100905971885) (leaf 124801482793059)) (.fork (leaf 5014110) (leaf 54303183)))))) (.fork (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 99517413531813))) (.fork (leaf 58186665) (.fork (leaf 105015105904807) (leaf 141304358985975)))) (.fork (.fork (leaf 4325759) (.fork (leaf 62129453998121) (leaf 54494462076))) (.fork (.fork (leaf 4407703) (leaf 457066963705)) (.fork (leaf 4456887) (leaf 645))))) (.fork (.fork (.fork (leaf 53778831) (.fork (leaf 4506061) (leaf 827006209981051255601953816590))) (.fork (leaf 138005018599603) (.fork (leaf 57645927) (leaf 40134925950981)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 52229017165851))) (.fork (.fork (leaf 464718308107) (leaf 54876693)) (.fork (leaf 132505178546321) (leaf 137997233119347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384717) (.fork (leaf 140204578857083) (leaf 124808194449539))) (.fork (leaf 55253571) (.fork (leaf 53332690001951) (leaf 40669405231)))) (.fork (.fork (leaf 52822711) (.fork (leaf 911196408632676376074215096368) (leaf 4522397))) (.fork (.fork (leaf 57088803) (leaf 105015105675311)) (.fork (leaf 67627146567723) (leaf 16408510665058967587))))) (.fork (.fork (.fork (leaf 56171187) (.fork (leaf 45501833335) (leaf 443509318355))) (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 53331750412361) (leaf 58006419)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4587989) (leaf 43432789811215))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 53332690018385)) (.fork (leaf 639) (leaf 1138976170883411369896697167948)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 106114751766673) (leaf 53332555767885))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 136904835801289) (leaf 16480616639220310139)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 448073278175) (leaf 114912724066449))) (.fork (.fork (leaf 141303956283625) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412))))) (.fork (.fork (.fork (leaf 51944013910) (.fork (leaf 454248047345) (leaf 130306960629957))) (.fork (leaf 822024830477183337389646970892) (.fork (leaf 138004616012003) (leaf 4473241)))) (.fork (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (.fork (leaf 114912858317001) (leaf 62128917192777)) (.fork (leaf 58383297) (leaf 15971660945005240323)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 55958169) (leaf 101717107974313))) (.fork (leaf 653) (.fork (leaf 4456927) (leaf 111610833232003)))) (.fork (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 4596271))) (.fork (leaf 52231030431771) (.fork (leaf 56892171) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954)))) (.fork (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4596271))) (.fork (.fork (leaf 61029942616163) (leaf 4571537)) (.fork (leaf 452368769771) (leaf 599)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 4424093) (leaf 96218475782191))) (.fork (leaf 53332287332425) (.fork (leaf 4210991) (leaf 85218258313243)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 671)) (.fork (leaf 54122937) (leaf 53331750412365))))) (.fork (.fork (.fork (leaf 473980461859) (.fork (leaf 4440493) (leaf 139105067180253))) (.fork (leaf 4473301) (.fork (leaf 118211393167559) (leaf 455590388467)))) (.fork (.fork (leaf 5218380) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826438291503) (.fork (leaf 16476099295160590435) (leaf 139104127393965))) (.fork (leaf 125909315919971) (.fork (leaf 54680061) (leaf 4301323)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4268551) (leaf 56630151028807))) (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 121510062301261) (leaf 4391281))))) (.fork (.fork (.fork (leaf 57269049) (.fork (leaf 141304224751809) (leaf 812149115899509319876720771140))) (.fork (leaf 4506089) (.fork (leaf 56351433) (leaf 5218911)))) (.fork (.fork (leaf 54335955) (.fork (leaf 4506063) (leaf 62128917192781))) (.fork (.fork (leaf 476799378221) (leaf 141304358985919)) (.fork (leaf 4522391) (leaf 55827081)))))) (.fork (.fork (.fork (.fork (leaf 43488321625) (.fork (leaf 85221614641283) (leaf 69826975162423))) (.fork (leaf 136905641074869) (.fork (leaf 472369652513) (leaf 38655893521)))) (.fork (.fork (leaf 4538755) (.fork (leaf 132507191861423) (leaf 127008828055651))) (.fork (.fork (leaf 55024167) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))))) (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 117110136316053) (leaf 452771472107))) (.fork (leaf 4424117) (.fork (leaf 69825498701855) (leaf 139103053717709)))) (.fork (.fork (leaf 4227441) (.fork (leaf 467805692693) (leaf 66526963769417))) (.fork (.fork (leaf 141304358969537) (leaf 26941189365777)) (.fork (leaf 62129722466349) (leaf 15935667331822084195)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1208304440598833875863278518376) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))) (.fork (leaf 4342113) (.fork (leaf 681) (leaf 96217938927759)))) (.fork (.fork (leaf 62128917192783) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 66524279119913))))) (.fork (.fork (.fork (leaf 53746059) (.fork (leaf 54428711542787) (leaf 4424141))) (.fork (leaf 138005152948451) (.fork (leaf 106113677893785) (leaf 40133315338245)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 4555265) (leaf 136903761928345))) (.fork (.fork (leaf 4440451) (leaf 4473289)) (.fork (leaf 102814740209691) (leaf 56711925)))))) (.fork (.fork (.fork (.fork (leaf 47245819920) (.fork (leaf 133606032564323) (leaf 132505178579089))) (.fork (leaf 137997098901611) (.fork (leaf 4506023) (leaf 141304224768245)))) (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 66528037642343) (leaf 105015642742935))) (.fork (.fork (leaf 42414448713) (leaf 110512261177481)) (.fork (leaf 62129856897103) (leaf 16512158879041675419))))) (.fork (.fork (.fork (leaf 138004481728683) (.fork (leaf 56498907) (leaf 140200551833775))) (.fork (leaf 124802288148579) (.fork (leaf 133) (leaf 54483429)))) (.fork (.fork (leaf 114912858316945) (.fork (leaf 62128917192721) (leaf 4522487))) (.fork (.fork (leaf 478410187567) (leaf 37933755179011)) (.fork (leaf 136904835899593) (leaf 55990941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115288703145) (.fork (leaf 871577492225609515379708264480) (leaf 112711552966797))) (.fork (leaf 57826173) (.fork (leaf 134702322065461) (leaf 4587979)))) (.fork (.fork (leaf 121506840682651) (.fork (leaf 466194883345) (leaf 4456897))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)) (.fork (leaf 451160662759) (leaf 139105066262651))))) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765))) (.fork (leaf 470624609051) (.fork (leaf 97318524526737) (leaf 1267728283084220669928156954752)))) (.fork (.fork (leaf 89619526868995) (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463))) (.fork (.fork (leaf 139104127590573) (leaf 102814874558491)) (.fork (leaf 463107498759) (leaf 4342033)))))) (.fork (.fork (.fork (.fork (leaf 4260217) (.fork (leaf 58384657) (leaf 72020360470531))) (.fork (leaf 138004481400955) (.fork (leaf 4440549) (leaf 55417431)))) (.fork (.fork (leaf 69825364353055) (.fork (leaf 53188935) (leaf 130306960662733))) (.fork (.fork (leaf 4334095) (leaf 57252663)) (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857))))) (.fork (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 4456937) (leaf 56335047))) (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569)))) (.fork (.fork (leaf 4456911) (.fork (leaf 62127843418185) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 96218744414351)) (.fork (leaf 141304358985967) (leaf 54628696190))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789404873) (.fork (leaf 4456855) (leaf 55810695))) (.fork (leaf 53332555800609) (.fork (leaf 43354087511) (leaf 1183547452611514839356069363806)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 4538829) (leaf 139104933028021))) (.fork (leaf 472235418401) (.fork (leaf 99513654517813) (leaf 4505987))))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 140203907735759) (leaf 133606166782051))) (.fork (leaf 54893079) (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)))) (.fork (.fork (leaf 58384719) (.fork (leaf 4506027) (leaf 140204578791547))) (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 50467438656) (leaf 452637237995)))))) (.fork (.fork (.fork (.fork (leaf 134702322327605) (.fork (leaf 4972590) (leaf 53328528793617))) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 4538781) (leaf 467671458581)))) (.fork (.fork (leaf 131404458745903) (.fork (leaf 141304358969585) (leaf 26941189365801))) (.fork (.fork (leaf 62129722662957) (leaf 16404006515675783203)) (.fork (leaf 460154348287) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 679) (.fork (leaf 1143923699357457876775989264462) (leaf 62127843434569))) (.fork (leaf 4571565) (.fork (leaf 4465183) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 119310501748873)) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607917) (.fork (leaf 68725987057749) (leaf 4407683))) (.fork (leaf 4424137) (.fork (leaf 16476112489837125755) (leaf 102814740275227)))) (.fork (.fork (leaf 137997233135739) (.fork (leaf 141303956283609) (leaf 4555259))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 4391293)) (.fork (leaf 92919001391241) (leaf 53385567))))) (.fork (.fork (.fork (leaf 53332555735117) (.fork (leaf 4522393) (leaf 124801482776643))) (.fork (leaf 53331750363153) (.fork (leaf 478275953455) (leaf 132506789388489)))) (.fork (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 43891023967))) (.fork (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852)) (.fork (leaf 57809787) (leaf 39058595863)))))) (.fork (.fork (.fork (.fork (leaf 140203773255855) (.fork (leaf 88521223397525) (leaf 466060649233))) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)))) (.fork (.fork (leaf 451026428647) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 4407723) (leaf 139105067032699)) (.fork (leaf 124807791796355) (leaf 50064736314))))) (.fork (.fork (.fork (leaf 4588003) (.fork (leaf 85222151577731) (leaf 40266702889))) (.fork (leaf 130306960629963) (.fork (leaf 911196409186092210183895384112) (leaf 4440477)))) (.fork (.fork (leaf 57072417) (.fork (leaf 66526963769429) (leaf 136904835670185))) (.fork (.fork (leaf 88520954912905) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 443375084243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (.fork (leaf 57990033) (leaf 4489645))) (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 66524279136309)))) (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 97318390276241) (leaf 1267728283084220674327277469824))) (.fork (.fork (leaf 119311307448473) (leaf 107212249784323)) (.fork (leaf 127008827564131) (leaf 46574649350))))) (.fork (.fork (.fork (leaf 447939044063) (.fork (leaf 4325753) (leaf 4440571))) (.fork (leaf 454113813233) (.fork (leaf 42334217674757) (leaf 130306155323469)))) (.fork (.fork (leaf 4424089) (.fork (leaf 461630923525) (leaf 673482905652448238364382052364))) (.fork (.fork (leaf 445120127705) (leaf 53331750395921)) (.fork (leaf 58219437) (leaf 105015105904783)))))) (.fork (.fork (.fork (.fork (leaf 457335431929) (.fork (leaf 649) (leaf 139104664461493))) (.fork (leaf 577) (.fork (leaf 4563499) (leaf 56875785)))) (.fork (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928)) (.fork (leaf 58384737) (leaf 138005018534011))))) (.fork (.fork (.fork (leaf 97318389293101) (.fork (leaf 65427854876743) (leaf 117110136348821))) (.fork (leaf 4440501) (.fork (leaf 121510330736797) (leaf 4260209)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 86322064891931) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 69823216607263) (leaf 113810124972175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440164409) (.fork (leaf 53331750412305) (leaf 124806046703747))) (.fork (leaf 58039191) (.fork (leaf 66528037642313) (leaf 119311441272983)))) (.fork (.fork (leaf 53762445) (.fork (leaf 4440525) (leaf 69827109511223))) (.fork (.fork (leaf 138005287166179) (leaf 57629541)) (.fork (leaf 99509896421429) (leaf 4465183))))) (.fork (.fork (.fork (leaf 18144022454287) (.fork (leaf 4506057) (leaf 464584073995))) (.fork (leaf 47380054034) (.fork (leaf 125909316690019) (leaf 54843921)))) (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 137997098901595) (leaf 130304812884013))) (.fork (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876)) (.fork (leaf 62129454243913) (leaf 633)))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (.fork (leaf 437468783299) (leaf 57432909))) (.fork (leaf 99517815234611) (.fork (leaf 119311441666201) (leaf 1129071441495734758279226654792)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 87421711769627))) (.fork (.fork (leaf 56515293) (leaf 54499815)) (.fork (leaf 7129) (leaf 105015105872015))))) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 106115288703129) (leaf 871577492225609516479219892256))) (.fork (leaf 4473333) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 56924943) (.fork (leaf 4489665) (leaf 49259331630))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281878,7960519303591570732368105534,64095750325580225478420028559431,3961659608259595000986059673673,127596536630518583376,116292382422731106390097,8451416384296620163979120724,8448998237527640862274719830,8451416384296690532723298392,559878120757257931113495510918467704,147384471687,109803245704,65881030035048251191742142430974096,8212023098997335974059544722,8151540208415268605921169555,3822993396831870252159535779988,36775956629,38923702422,40534511767,43219194008,44830003353,45366939802,49125494939,53957922972,54494859421,55568732318,56105668767,57179541664,57716478113,58253414562,59327287459,59864223908,62548906149,64159715494,64696651943,66307461288,66844397737,170744811690,1901354979500,1907260625069,127989809984170758319,15624128417435834,15575371702440123,1038482444534174224814270,8451416384314775299976958170,303476245283290184458277087,64095780548725715844149396213984,1761687081195,120541450477,122688147695,146312696048,125911208177,170726461682,305741993610885359085577106872766697715,150605435124,148996395255,145238757624,124298760441,146312433914,86238722273439383881367815941645631050595296612611,147384996100,64095819234351943512282986811653,114098213128,117432083801528930580,244597424051107799771622916636940865814,252573684006177816238196290913606439191,2463393257453686275661113176232803580421133733826855,8153984033592630577723019562,4482700129461215894136961126892461297964,106551312390378294972717,281815158975264327168581929053797486894,145775431983,150606221616,1840079802673,959924146214113622600290611,3644632100508856551023087980858,15324652449206593,1797660381508,15320253865824581,1031704150026294503215432,1798198038861,311057201673539447808240220712296157524,148997968221,126769088193474859359,1846523040097,1852427899235,66797251107861371433813862617448,1834710438249,306806014093868873628156406454549713856738529644,15223485031092597,14634074856264054,14682453367886199,1786386157944,281811021314183953288591506789509632377,121467801659600867706,15474204284391803,15421421283807612,148459786626,123125328636371276163,15131114779873668,69235813989854400959545846600070,126764729727234609543,38682501290526603175637321275183071092642189,4721985020816235739213540194724495856017,70581075010332554258768285503894,1051739546661867618931098,567179788214572678761046820105851298,147386044835,3693336544184603045,122688934311,15025548778312106,244597423605448176703030321461914472885,306806014145044151465875667561346285677531795895,127197027064102097336,148458738107,147386438076,69927305056287634861903425376702,311059716959742275538589418610991174080,14928779943711169,122296565148254540226,135573836228,572681748346290966598018158214353358,127161046494980149712,1051739115552189626388945,8398524109233535368553402834,8345329897430965788102201811,295711850490400802773301717126926162590477423060,126372767029025149397,8371927150906203168004215254,297674348734978722019849352818881531852751999447,299636857868592382736427819338824338931609342424,300618112435399213094717052598795742471038013913,305740289611161949215212099532488085979,38682441475266792854423040603865357403099621,4692738435204877347167925724912043528683,1051738754028333201691125,128386126751916298744,70580990671228353688033663226362,8451413137669663191098036731,124299547132,124300726781,90989004122520579011121121537226811674958311461375]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 823960036578300728552485108608016013161515192549335695819765138708580885726030218128941731990694611256629973724025370223293277547277489120544762800917159557394994409112402725881093510476470699921138720427752237811552150619707609677686901107295794009833912219006042689897804972849203478574234735081632677442389455988964270004196714993649634932590687229275144056122385322955532176330135619991953174952714873103122544572593252937335224240489680327975624326277398446186857428332678475136443765365905410957449887459487263923452741380669887084609080122981782919617658990975182005459260764944389274573120298719640782645352649057008973547722982898001672921051267178519142751501137922016040396082669005121492286672395911619687170978556529292516787185213757722229684226398187058451552169281820045774983970232813417499788774441049037831985190036746347706945217752780882793632660038596292687441215430288680686870106826766620562266449867579607614451040287240459422910373143147629311703052556266745068663891810053881900245948962500548375892536470142894434622855131811591113252484747618892335949816260549323272196495251441010101266155531372595679374377315365622331686766030683900280492831133276982849790116660291320247860860907243939898738383041221847303177916918831894044720461390877538771847178009667216158146348081514383712373399500760074939862534211257907375935052809134305487283758383455968015359166717356841556337691783937527445796571853435299683961880479529888219400402609477612011810375102916991356408206791075180421247853640146892884412956478635759741402849792170399262381144726560561737661009724004569629596007271005040914823642440256091349108964686651564260790465675755916986797539216271613137841439320951740008746677907884150459038778975131739683265040198269726717362612753461096174306222371141450147198292637153886893911014815520369184222734567339818080568876624396842079950118851241871201380614329389667805370603408239922457052138706457083288672027055297255713821813844296584825283551651656012869569485097219267299508614394622683197020224714823196929100744190909335813942112627043016295638894910550571975915354058899679935710435376600705198612179448211846489861353510027960885899818120617631033583279108947129066898528115038745273685233589105607047483368996741307324725444789760586545333878563376135854262726514001367958184401352772427171937486179110395084929158992204337119257596828163116809739427160925777897408644185860634240917664077102590822824623135994724573606331307577088567886227148682211858952388183350188678219774765579704683568982209019996795015250952568372515712825618461346952590244449479796972514039764948138070898411031681946630001538018056457459552241575746732636309610597243430912202546031470879519561805107649657217919002834444922841842142001702516643079303494715842936044814960394639452224610400177648259367344631728199340126974598405900261901363526008893300465817567641099472867229668715463081172370043006409694976587820553025660720589931957943253108637167777847674702632094120919463984066241822807129256494385504543207377476139699254251281562139343274314380176390798971640965111132352892165980759078325743320729028926840500008202878726926542411718442725308533110388625999286366662383746008559266452089795883722695486686118264895501709693059498633032604780057722749673678629242317933324268841056168849523542797905694486271499364745237526738193361451407306609925484773622452981034)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1041729071504341245628932,121503834854666342918,126764681347112178183,123918058929422537225,8451413137669733559842214411,244591987919667144500475095206665294348,121936281575574475277,150607008270,68800059097207241285037682954768,90989004122520579011160741663113041916900956967441,303082807363423605350829432214898610715,69235813985132034476676201386525,20402606625,1870148244002,15122317612913187,69907439983678096490954147074599,70581075010332608579074835452459,123763724844,15623750214062639,145237971511,120674974606304743993,69235813991036703948119510979134,4736615763168766612058005986942802563649,14730843690865219,69235815202176403069772645077575,69235818830280045900932190638666,549169008486529847832570688017601109,303082401606292808860307489078749958743,2439314832576714665409562650273912344023641,15623756119839322,121900248380509000283,82949852973047826185738552011429001487106198213213,76006292801014731719675900597689718104484476097120,9278111914186368618124499584624895065051239011,46710264420,148457951847,300614900168524547687631523201601173422400967273,1045270882404120682926700,127596536656289436270,2047303558353575475705379100190985248477807,2463368236017573524301948373156901668959524023800433,1038482426519775446143604,297762730957926503398663511738679300725,244597423605445758851427121000583959158,69927249525980883532012458185336,1798197318265,1785849221754,122296560900822831739,1051739561584473791107715,14179337922351768,64578777929998067599363836842670,305741993452410899726924217510437196463,34400759437766595860423767918940848,37484250259842012524943799266415283,1845984662197,1038482372476579113145014,91205815545595169119144102595290340506829717893443307719711795898847930,1845986103995,14808364562631199524194012085828302203164725954,1031663868564554741027523,1031694024579704590013126,2463394331079944608313490993815021887235901492400839,2308641085631612934034811810755975228691147,36843219267795362675362925625846748806222555,8451637450077511537241461471,14836409692426976,69927251863552292394157164565228,1047162827177465470486452871157899746184854482593674135963113333102018295788594014706224435985,311059554541992192645243296406311113494,229802758305416460281721739914120321323277024082114138974052483103061203587884,112159807061185119556413,568964071288992016606545408835970449154111652309287778106543131793786803142862316117048503759449004020616,233962301564917945434110957298710516618,273838817514224541561380520730142053259,3587174829073342731117623585360461341480042761515071641564304070090420316750327330002637196203920887349086690240460375813388560927593722698903660237066552199202466306756481539740635,3532916830052065720216505359497654580619516680362685660142394783882068369516215957873071085,4414061839570628420336541305037960212955744729154950996167512260577941277729904916034076178460452685287293870173330355617265718271]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2452932698905080527345612449623736299838309369032306951822368203468077135216655098946435885575165254880861090964109964814791889460785558655720008395395007551250440775007085192488300865158588642563220773137798694066949194092014886497228274025128487617688417296899464153540378350128863625130099210958766916158530474069250298837524626149784810226393631732973696343709079571418828260097556288017490573554931868196386984482711686547105967708647973723444647986696393481855121333891216037239886659130746342444496964996663834419030243374262668964900975973275050020689802531176436526785291584424706673659577833931963399751269001133410318111332157334051443831852330076114287275477255903831896633902464914978881159350586219412254874845474071311352913477931386817160307220332061883429259594365789013217059120293278517022967186084214638710203493453829980779633198050566322387675047603735639481739457902910554287095136784956524833884805325637346053949034307629577537812753923662168096357183619898641074290477553394542799479520161449463898634179181353925255605564116610155385313376046748997088798037036324290304116179831961466160069444483881718798781335743135916821658494992535110686551189736575790439046567741245512889513246108342672564901983320742920872310908328378091969240577684880212379828573577718605050911102024832813909017691003797867635354137834996575038717541396643161791480660098909437678306336190023261550469831674956260975027890275077722049573943857718502929113049101524976517396105942593714715002503490740613480233944438029116978482825631584538315160989773249389937462470932930057941101097828745716583561341583991582639802760515954383306892919280075376358015337863086189333507292866449084975982516271585299758125984534601446936914278782556985707453560677157484170761983751106815848142017272061319559224465558331475514116086479444547604435140672438043733242484410863694292655902976704090970284684692752181957017665201143994461647457412836933933243136366631639387059156304872594071577701623720610561957651462202479197374416978425694706391785424878318377858589282136536873098674834595742321989003017726115109448373030535755699111960532731962120612028408585463225664562719211355580555396501637628924793439466712680498642266145314585416447577504063327020830855881601388686050560383717744595091119426446464136761632577508488080730217703468935081697765497500444681528311375859777971277856008295514844050340124968419325553635151101900754851453784938694342541840951330712668179600950622230943981544419413255298611310035815381305241189447512729081622311227013991813619025016442046608160830216124285901056427751823581602752213872194684792056877040270068230766299041674992828541952470131360821229783251696179561703098300470619445361780835738566282645800372808121885087640490437571639201888942405031176390440483629242355390856951355850963702716288370806107184280146954374950425027733227455150615835930946614862391317066310744202879186558153562241424013380454650941142986734235985262762491479724181581765412093734931314838180664549765979684549967122523666409739193540694487480661063987889226)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [316485544797274180443555514090550505876644370156726729980507041507110748880786979456880740650171038911055903192094205,2504638410930206115896554092240310257161727]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 16322638982420573109889627866153346855206324361117034972483471641599151208939119829240328831160238566016411367924929054320324022630814259033287673954374214278547818199077923620781943209056391626358116910393404408388831764674002960102284359220677886647225530926991739082241235234136911035227602537913411818584930748020986457552522432631365354337380754509102135287834795594606902538765440977998057557483490686499661543265143740542165607699352025900955141105157774009442747712099711092314381491985622169444420218347828852415601781378080505905161626405606265462036210051431796262597344658125642928527508653258946987977714907388309278720389627437438559432511687273885967360255963564280508328395110550880446279321318365009028718314569840387737020272187553974760219933972841799628299920250091242126829857497367729033167980783235984197837474310151205694817613695414772018118102770084767889800817372726631025090191132935870078930008798730742515504262511212945864008467662510479451447340340088261162082872995666462245855591191340761710705212613099583495605915936015868888885106379820664579763169793647226378449682434913432766214732929999423946648964843786223865998552055639120348757683079746241030593212354193809508056543090568954214912319608538675030667790133272775873334117863313870287312149008274833926719710457571970661997793400849097400735944459328631867833329513318161204373246569368812417095137301659848771757923048014500876207764001346287324330353050213608043615738906883660405731500969123828533855692795809761840492558872435192371176208325474967631464936013814405612548441569444525052801953326305496006239737979698892606753523672409699083695335008569724427056399051534667483354172177334746421256482521743022126484689113442679030569762270880535552995717647478967526800166735069011270500549851978493000410257593008592017575360602705935234998014802229951359085208789709136941051216798314644394809254350077191024408553949131282895338206358482346322892996799494638161382201336115855719390785507574103327655983980804218470009915914219231109957374462616803918057504332865217055663122011722132264392998426289269102806465688561951029453670660491436629858820065502741701964896341072055328233899886957088003702271944530575518487789918502317122765231579669954061159509645336219137324516517482726552974110618370440162883042951038309433270346183648048307938366490357441261800439193264647832283677161437846380961262593825163852779728013246730237081136323377810100250911162741273418659766982672760043184372804484815186294239881414512837849368984284098463371283885027278701624730161227710638808260115821998393155329136070948650360088542052719751197463730238865155889539603850107163771616)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4833217762395335503453115127296,294727710329122482856842314450283737656615605764,64551381168808963453445864527369,2463369707866756627323075714514307663751383418508810,294727503436112868856256979138711479457180390928,2480175281828527252989623023218144979307653362718228,128386078372599272983,294727503436113517893364295992165045769221543453,2480175281828532569901606162881636594535894484096546,283144549279841255679351079270186554946,9833197860365142662722582444608522269206364668666198791756,373572926939855612847598104789332007493302650327950485831642093139,305741993333568655955527711118776997468,4338039321449963725856814863965,3961699507091521129016755230304,4337971620718603565688125331041,274454940333379726998607464,148459984489,123918058931033347691,303467979844908465599125104,69235813991036703948121926899313,8451637449356935600889206386,38682441475266792854423040459743572257478259,4199311454362698736779508881012,29857420400348812579478538015905397,249909548939914125583305533325630412406,37970849813664483375029323816408696,37971156855437289494456716139042425,34400759437766595860423767918646906,244591987919674399236038446894653281915,36997363477330665144080504037938812,36997413008230420575052420924675709,124841914569315861113734249412374753267894652014325082377304378582840561702818120713999998,3961659608259324778411347678849,4912437462133768681051288770178,4516285764802221305012859180675,2693854246634682870958395889286,3644650234838908665829292250759,3248480404358026903089244673672,3644650234838872628229737813641,3644650234838908665822849799818,3307908780684086572791647114891,288462110706147077643479683010251003533,4516285765982939033117445461646,4516266421989107470946063881871,4654951976229964090230274463376,4635142516864261006841076127377,4991675297235325671585865275026,4635142517454556817199781779092,4833217762395335503453114078869,3961620920271913868842934474390,3961659608259595000986596677271,4575694797429831507103957063320,4575714140242945341170752362137,4575714142308998702820923479706,29856974738307892383682901658998427,11107018054345552226680508951688139331301643934,10527187777519456040206032219439163946605876895,10125714474249002219938788087332641783094023840,1762224019107,1774036620964,1810548299429,1834173503142,1881960847015,1894310385320,5486784809631421341623958738601,44461379309302662587322272380753578,44785977091124784314196519618746027,45434994447018386152554990564087469,44786076203709068153779755927017134,45435113311025921607346067968169647,44461557650050641426996599906440880,38803245693227757678421519636638503999542961,2874872264247390952104575085562689161172658,2918428407213271075427887035313955492239027,4736724327786593931330864671223300691636,350936555694264008684753275828303763125,5397653126802873961831221794487,44217990394058842542234905365321401,44218069622222537542325996582737595,44218049870799285927118155486926525,7883151592712914041070687938,2836760639152245844196677129530331121489604,42269789607494636109080268566763206,138791065287,145236924104,43893650181148394655126076870432458,5556109451831402637018309695180,45516064608692549449367529447626446,45516143836856244449458620665042640,142551586513,142551324370,43567685481380364176538565123380948,147387094741,5437267208060006130627993769687,44542588175880964269109152603313881,148459919066,148458673883,148458936028,148460836573,5476881289317138299424765744863,44867027501375695995801217406473953,148998493922,45029286778204909359192795416762084,45029465118952888198867122942449382,140940973799,142014453480,547221897164575450549104420306556649,125539552712201344747,126332283006326478572,69235813992955435547764557420271,20449310455514348980542587334955440550754389723998951153,124314472455802132210,127989809983096887027,8615846824533484254498002676,123125280256248846070,1363491687994655295194305403493528952495359493558375421118093049,36843219267795729181776880734129774940722941,20581011483309967300662135147549541206344407796368381695,554523564621892117937061686239762177,554523564621893003380777224298436355,20581013675562423297016512512497912166467190475425158917,1381570182393188880115695332708507374727167746407988918059374345,20712714703358041617136060325092012822057208547794589451,124710789224084608780,125539504332078913294,4586521565243464228630873813984763254545,125539552713275217683,4601143073207005451210001295472451393302,4586521565253371375722615702271308928793,127125013299914675998,127989761602974455583,119053577583770801953,119089610778836277027,2446561234797210523110083674248618932950493726611238,2446561502406152905477561379930793122418606846613288,120674974607915554602,120711007802981029676,164235002993937115360343641973446269254755120198856571197231,8100778310805555430850565938,543652193074331871110774166021543732,165313915777686195891556196268150291838634065285066529019702,36472992052585609469737219363277668569782074,3049092192575986951805936803254530428999484,2967424424514961720574726897470906058250047,3010980567480841843898038847222172389316418,281816538773390250736617320422144317252,304413576891686011279253352534727825223,34401264526975211570229864595396425,34401264526975211570229864594413387,34401264526975211516177872167638861,34401264523347696187571036261455694,34400789154372610601545474997753680,34238985495088146722386423364818770,40729594281769365617581106337093460,220661827365028850651958753277446887256,3005520094411442905564027346306787143685978,2983742022928502843902371371431153978152796,3016409130152912936394855333744603726452574,3049097510705073143356518418895975847991136,2967408469316297797656129390274429104002915,3054520755248058044302753289776961766135654,356911753345538916631358250414921553769,2989207814126987973786964487987984642774892,3010985219048204716938492022647257755359087,138254397739697641925968771811759232881,1132582020774673485057561870645615002916723,128285350109823019194969492106852177788,269850890078505622205132797574035642237,34400878286055439148925267734697854,613662988083073577086339528817298108046152863773988741,1048517491344462476842886,8533844406189608695457748874,271180036964486970131713954655714940811,1051738321682768973371283,81963795899049060263582316836150626851599763541182996311447447,10005346179083137239206825704513470441249777844325100296089,1200322533848503397653905543565075848527577961305216925,568949567110239497726448377653204894,565379863012743101186143503030163363,121467608145554380710,8151546701669182551683340200,4601143073207005451210001302069521160105,4601143073197098295116248308012542859178,69909257002875334939249959606188,8615847119681389467405227953,316485093822022964657423618962793620272544305471021566605897390367132064258839740283392343500348278211484140731209719,291121621600943313329662244648699140090,32453915548341664379848678221158395,68344497162750221343874805241854,8151566181430924388969846783]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 27455473480395180641126212199285849525840470996630729875344054232920566856852380130232801671946178834263094198780268865112857789957200839654880641388959158465293536166946984861868061134217527332534416808427580928401673356120367070744804750569545440948777474742647394805916198548230299749653941523106607345002363916548003355479639899492785097682674516472945774375249290136831986750371093959702828588292018792599128545470559704147974211702256966301758331601576428588949431144047176575690788885724379397006647009424286794942536813553522164470267377243630710152297128643069762561540753104193966279821841096960989120958338090883269437583146993647344737422921135668026813548372781394420892576201519215596961390123253334473640495388743009449422498068130990112488862650993768398823433710458197137559978918184762866896395574147751995717677987540799171664765164364083394387261146342977921843940845737059425509895673488040940203831219447422647846262942462281750721415052322513176763314318769682473435402672181531841031485830131778486850522442065593304036448231996284972100232065399673983410600393606015890559763766342874286914103429169941831707486061565439079999373837772241318367796028081940808439240544198586249305285751934137671229263104023195477993081165477395558117854548910847760525055751033952407704431976768741842804512072830734172662166973820572011100160585846923416353943514571351819270710803946101914553460093241628899650652812324462213470239616505954434879185668593780351944801098349528795998876345083245572977768131941388892696269437824717662264111827517962250568213419824873550528563377388629643756240130487386034471670991956309895668242076461721918741896456635038051555174843767307523685147402781632532079155599432404244860723962756124223579102228223575155095120283726200380639138115469458746778301592100096710907954828798858831961171200058913137919296065504695883868896017094567910996299191795825035871856516170360776137751956905313634768989158303754674433566890819364467587760174410222688159910666763433591263736202887164020414404559260689917290315243328546652425194499643573866264977630986799597529828696984923593475783388133874952869193451964856304313306010714752820623066711162033169534372046976396544704172758124489797623695437235351207614396252956823674253303089204425401096831780818454138855288142394617211600479455255163779989328013061771067066619950989450209200106516752343430011813876739569665882954786776684586142043965491692202566886394656971142081519108583820901158089529484514914433151011605382161796692896687026159173105896608066551062106252821052575034365731150450024730930665933035921007257344216804269071521697937885904197358724023011235103473905051525794842854456564212415908934857142549967188567808982724202608145046006567986125561568301054279526075241431991043963741986403409404089695002184940206985753176195240011359131547254272604144929697077447771978392261288391585659473387987898154099128929845000615852259558864113442087049038985895703651074092711093653252134998065263599250338295714483744850271286102584501682022298999026097700069584680084577656228469789126532072677980522008282967089560965956520138923583546917704901872339092348694160776308407667968661672264589279394217440960905945680959724678059797602661996395016724929486123588008232363630094410476120919778033327488860550906224236658865052832950687768987796300587235344724623372700299746962275616315679970555421700186439077003182501706029847605232545181998245308322362860594311276611956603973498287383523799718548641381701498024683656387494761891684377309011004789799019661262597362597213762457277919903333515254585937617694100958)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20179914781708418307435938378439468469591596876370647040,29856974733472189069246165476153346,2528404835860443725976560200831394409621114507597827,1051739150345117590460421,8534839054684247048303482889,6106183671488557515324260701737316756078828365404967114763,233962301564954213651421278132505647116,70580908382810644895949970020368,169727544830420426804640896627523587605098981779849223444499,559878120758468183801602772959041561,2414425013565034271284874415133313905453662042429468,2989207147565264664949718650439538203858976,36472992052585668895694808339989382037313569,559878120776602071095822210579634210,44866611522087620568610942036580388,162052959838265000531705310262532193951332374688093405878310,8425041082045989695397926951,565394975812547989158280073147684906,38133366595321380386980485113419820,3010980567156293577258751758876491555903534,281815159004983351772886099363722729519,8424816769656296485252339760,8478009210553350222332926003,47410067303607049274180023143375695614673243275308756244469822,311059879060554316209290791732513970241,112692685562221422453917425194896618833640752834509375247128646,308643168439995572018584381779754583564553918535,29856974723800044138097053927774281,94225387176225045091454045822139853057371968717903597180683539294820428,2592649582828926664918225603700683181177250990585798594271904800909576985156170285846554868479068298728676461804232218701,22068053987224314990913578076608591,169727598727312522201663654989817511791026770331265650497619,772094465794574496959011806410387358098483168715273276081733441980580665438,4601143073197098299838614790882188073055,529029348126754341461529853155186784,4333299087964585534618404165182371764322,2504638410930206119524807686988434405169272,1041729107541934894618797,29856974723800044570458011318130862,1048517509358860717889711,69909257002875335211928843458737,576495772315336434556851234006440114,8507248038050141200851736759,38803245693227757678420338756772017273739448,38803245693227757678420338630653635521321145,6447142319150858909399628438968784335948593813611536967681907788075059638278346,567244099596145945448374876422084812,567245862637950685594807562069448910,2504629105766209310339425597183171434551506,37403100767231881279788628933220563,4565791277115548464904764070161,35993874479960987539138376892725452395583769,169752217437769039745943613618941053691147401288554154301732,568345401279506871302827397203494409538756679151001177776877153522837654543884173131398087015065293855936759078737172517460279,84777220636105822507281525392658216848435351492920,88065599303766800461034770020027872485936325564865,2529419430956041905463814475575680474331750831593929,38067225435891838160488710591369944214870475,169727529877431889180158081332230656953364336515955623565778,68560266232704719419555097450964,86969250149989059298924729767642380285697034983894,1427333270432417236894317547790989642561363131128142031997606363,233962301564917944548451073376853662172,305741993521735540893473452034923829728,3971599401071679767019979741665,307071221517524085315119916800511416804,316485544778894835089244452738716134522299716410460507030199507423721438318278103361976339932375558201269095200037349,169727598725120269745667300612452563420066647548586593720806,37731153544924371999155402544650001451356125863703265789184313177263048558504873340872915826396223550665628162535,4677450348870318467740678905837886708201,308768000409546273543840592496211931698878585325,69909260629505039838295317289456,20718696629559637002780267888270076797060153889377065457,69691380764739191543320626665970,668118443199748233487358887487123247338690277901155521496604482035,2510068968174556502761353917886132627806708,2529505155020585054826094090443733931412587174959612,37565082768461885326683385545234943]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 414187789529453330020921653331739760803664032188871291897866051740735929692666036098512122024845450615861441163040669019149222285979736407276390976295564180137569169738594743194617847231160327098878120293384081591686909461764708881763305556723985075178972655866327190181110512205993334801064970673121572328965823733774747926339662059388264321313869629007735880358520076290157424819632777332747357725728450163195161203035707485950415593296844649260933473741533763082281351561246182115449027302390514315048676090872266391957536607954562185051862087426297396943763660622411795821711813114592266595345681279883241175212688432729878685554482573070862610789152509539658895372670258607456092862369531106784502581506238509367927565868402039800472692676001832277419287073583824069196107508838150370623627095785284577429442540312472079791854931575278234544551897027432090350935333124356807643361521744780184285431102034695592632711458381801078534560781809005867230607175566069577746444556861295601008494243168060174620198488243414331642284537963279405782609654921238189651803979758991267807381301183280228038497803723988067950155762089882833463355738438148803132359370406653729863000145176667597213151742409168278909858919558005741519261590335116976418460319037957504509610308202247746899971519860951276943021221253528892171760760258718238940211674162149725353258844330458739660022757674091234142798811895162675556693422454180820415894437027241541953174127603405719271581979333363652967623510917725204757578877302262069109444117026761603303885027857988902786217419790414000340317474098519051553188324069772940548818638773487594357013189452303296226975037300199217510105599211087883630942572108824671181671803795212294914188722162072810688609264641810278901390452177682329247683702999982811373249232985505932048313815696512270842678873416483948796911116158438051283124977901402053591541641393467216579465832965503229899778446298844394021591486051371813654054118518051005945243978451065351580611853909877119897934581595298074182904733198718672953998058864328939551772222970075027252732304427505450903056057860164413261790291285647609766951694382473030735870468930296882831615729926442433299508182267722220558514590972156899977321591252100638111931307659216536605335350846640926949436756118586600594229004239470979370077567016641344602468524018050920573714625768293137449114858178965342187453044154060667376006185152625118077496994405422245300346657096812062900022812195024738524966492795639409009329636402540267257356278752729572763176165248913298246848011913262139915941240048497519901940005250979488944093482556746839076897390379057183249802132173038955139072098735317776809494160123741089653725739539756897955697330727961421147026037050346874505021680200655990362215847549706344251819543609511572085670647792247692577930047381076101340014618051523768754326157768009031455376926115447964083669596335733197039506899488615541309053430879570185171211399530830957610138976125878475164153004740963573063512736925537436918654941814237270586600329400501701221235848428708096892522148578004582595845273)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [10750195229504924530900638385899874640948468225,13462192202121359847001220799047259119167702938662655924738,20721706229928632769135362788915068366131907546857347588,20721706229928632769135362868149275509494318279295408652,4050791291088142380778796620301,38803245693227757678422257506401452381608462,38803245693227757678422257308210083428473365,233962301257902770176578692055997323798,20721706229928632769135362788909023146701995238279780896,2510068970770784175907760409381112818539076,2576645459536133179916172418750414545894723589624125493143685989384041162210950453478098539546105898431103376662020392303104200227456853056128,165902421007430630589695647152463485231051963666985352534657,52155274410878335927326840701362875666628299095328464895110295665155369186408962763,4686346986182354458751668137366489224047621268940775226901654333778937933929588680422426951957134875793446756796384656654677940997,1390610165232238099614134030763306738370638847202103193080568608,311059879060545852547961868610879724340,316485093822031923636392264989510646413879343003778563388080772242193082660358370507224158616829094985889188512111543,4686347482216420674302857210830141196339285072486701392999552088893240562641795956466454814794794633820679352451519128045212507125,3599349733833916647691209473538986894128210487209323643878191389466834668592737641597758792539517194462989913728490785557246680859314570754571756385603830118891763477861288686754815]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 534882692063407649428129880408924554485802605581146877008725009173498116560358091442857395885118219365385272958955297449027002336952219467389922010965825391110965455453466511522928580540267904659376980464000847841549557961094298771537567816858555467325843456469702011448720674489327590664638328219192537981767132467054899738201836571979782840819540335528019784706845183894109890562320355460938328540902305465124689830169693383106762307966594426145517234993573650305723925810297530606419953889702308907199825727413202343977740077389928059561862851760512459746759892898392969845748150480479644075218810738959475734659410035557507136502791457248552822256963135408155131945302802959321220380423038215598864987607131198740229545507934950353881222023340220074068448408818067225185970611952994577812925999476748734587314867354461605801333842810624283976453076048852505782694211108397168655576787481148176329497202428103247392144283072878606186345956321059499996952680652277830249423707269585631162794586694314627986665644204576214138317502662408132161837735167586842515108080854689727610278436461571593961687472111662464612432387747738315255101626598723999515486713476594292828353191842128843085577299831101539872903894155779957699013172997878419669856453237913104538829401984441851668771696996360014441328126417564888024699744989861436572811550819176975020107986130488572415524638687071168949134747006510685327912408155406360138354296266139408862529738563937689154076934555162626322362017609623994060602459012954898717839889506165742451783932420598076911015700572201740031995824700916365734779732971774065467899786098473007589444858745737240167807876496717928618117930066461596733263215615502901230170154006695048611614863048114644527028180408470089638288162533235871999605795319167614011202829199348259305146166263890881522726481893613024724547045206370143482960641255271719889320283319844504621656140713188191333511306904992913491206563429702936768290072884231231409066106491605651126134332402730457578175422579106225759513056236013269378928276066891531091136275335421214684461113942587254781699180927129611004596907387963933681972824132667250004182151425747839231080327816865265753168829179753006481061666312605122278757590770118314971436776135975705255307202354436282529318053148432109326921762372038992430733840949610531554848222621707797279495081816403258393927147905631139412652570258811289732255178267428949891959044464170933879912986537040442417876910987685407472288516832269527654948071487937312510813820016167876035537458999392676187916081836418764388274056577207014217755919887436454460775561283377562922366366083152722644432291654485364808336456648924453702282151261074848186807373338842205509373513387967907543089626927628934373987908645481333781519234706499120209584568276296306193473746139228876700930458170381369027115395442567057)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [93333026769204841105134687100128323650093144213287427542251507205708899,316485093675216654965784015300837639939677164681553070569031418029900716521120099812620097424843162169070643400776805,316485093822000566389148592043930177239010728892533229875801409949106402241883163882283125141324349568118687340272742,570911811031785120832488057880517738,169752217435575359889763520031282538038665948287669267504279,2439272291520546181833897151003737662168216,21315083857701155874132359452086051263579278645962696690645010575809065982919965263728252195231006647723678809608084191093779368154014854328458448,69832019242888997112257141036199531846182686015459819257561268410191248460271073282124827113774500359542849135721463258372,570911811031784087796805531636145415,16876757536584184805416109840309512,20718694437307181006425890523321705836937371210320289033,169727529870855131812169018200254639577145529298758672686347,577682877372463777434701779486825118722470003643843229721861425579534267898717341816902441969324868555890275628026240729980177,2571157996416705850811686707949459252914671842663699,2592645885283025596789680054481664754682304821929894867824296627312427145506295135299139713569246397174712128700403522836,82949496123009036024259339172263595141234641116472,1924191440157815650820011098602058517419696570186194820708421780490682762281799245056937099788757867881,173989520115618166283477450740342681830030710119492955126843080470354956007387361665884204442884089731018610917268067279383403908,233962301564946960096539601573296217477,11390226340037789137928426796463227281009790090091189766027393211782,29856974740725743986883362989514119,99064257934,2592645887387374837479702653295569103396567119396066336921602551461861722244723430788488362886721208280967075591656414680,1425322148787144018194247276464887249551611572325471776855980675508624203035470349607023630359274744587091956449695485899876327333345,21726826649243873892561580633093673884760516709524462606919077720742796951798248954448344818011130493588149428092178271372992428360414850986384877,440733876746030042444755127512392721958456606715030758519505696526159654510016182872395824514368044633300126162032710330344409930764758591189082642945480197463071422580858658295,1749122754808927709573673392325510538832293770445808391622138626096386800640892415]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 12783271983123035613058781971058982152632106349392051980439354281711399720056876302770068317066845950429862516901141450224455273097027864202283905621232552978561133970872067872616070297706676924957669825009159671425757611484539770541672734335484830862769770746801918658899153816236104046280515488963774460294798273673815604677607085475358334888243298512672838928556107169886944507849882350300700516862172646593582207907568906960989006162460102706819481747182104465078200344043596794974454745231113339654105121094518484946148040128012396372245182048738333260523721998403501878204492387051494656751582738090138338490601568310238350574758663285452856159036021877705998951789179260314930707900533403129577579110095151804355169826082231641427020682346393930388018675599798974084108089590721404575994187431141474831931799972850786232749389613606802938648845051429520931131044364849839294567650514622281681312645330712904372094327748102945550887055428761615111531139710730627888123052221547773603372306849876620970420393444042647724400586172855951865915273575505557389579297209832386365085900740572233581129640123242753010259163669713246861267823956052611696167559086385380699589670686256557021180207180398364984363201098989948054606741470720367377984323017819256292659222377019930800024549492994604432854286450609581988168322367896269597779185059669656833489106297242412109897533290192990426190607958273607553302101808385241111159703162411266698610117924643256014903314384301566218944301750110285093016357907784073633865996457938016782723722906913655252351521459190236805835274580083593030935155214735730062792089864709028059601418578804090948506618384076454513425244374955322293421807149704186024675824977546069225583948881863899110861466545431351551259529086976981067366085998303243707649350144744818799597212644797029552841719978355384848824876451695134812057139156728794017051330688393975874002204126709012300660187508605332856582979203074969002861134865786331908507295299508578318188002609814385582099784071264557188231487737361916273592021285379100651063947323026429902770271743894291122561967128695387775826117344406115134101426406075207619641932454535151417255072065672861314233777628042576874538292078580876467638094640550124706429385567885700897815627392767543419751947407305451269212910866045831738060774267379146566720699353297835443095912109530937846137414594088362368176205474807587977854866030779122622258551578697972856139521151974379449484754170788226992849947010593658685450575363009359231402802752071250123089508880851573610189544602267656814856345827179671529657303193676030166944574397152921208311496882238879887051719919210704576938132503733411365890736957076631098915196494529309922830003993561653946876246540648238287947617958074514364019084445701332740412791585161738669242479883217693360998342220925)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [21238955092238545688901055998576987528079920668883417373882211971478876465733835266370187912123288633166224242600139540242020,154937015138809254694170919531910883788521989447271,2618775939384492021483215803750424617127164541440197433327019926301986499989787783583909049166522228677199813830810140022453707852668282707587,2484486035452365732348993690130083810421761887920963986706572982180859596709468788732244247779089309845021255750108308223319294975713,297762730888598233683335595109912682210,2504646386298061983148020118602669902372582,177966007217056598612347537190248125327027367134225253281073570044359382935156023527478554336601465605832707975855121951513074517997314730941172784939,317620749647430401280254053907594785046408110313495454198063177521,2009193922800523501053750084256270831230772,23238743155935197955665223674300670464323133302,1425322149861390251616055687674332030127423222360506889125694141773932161543211974626316222932138838078441258086562306460273080377243,173989520115618166283477450740342681830030709512386691510739828553298852836007608142914859794771285731630001893746228438323273649,2592645887387374837479702653295569103396567119396066336921602551461861722244723430788488362886721208280967075591656415178,20419543004659319796777816386248733029396116120059803815885510601598863770703791306089809364483199839100696386868983319064086000938707736235974627,173989520115618166283477450740342681830030709512386691510739828553298853301886252566145072735708781985323993713842921582138335220,21455451510349263735861336817834213559315709208063021408858644130653557678119492729370502578122318219349116320356195182512982962107334306320982015]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 15225909447774752270220516786888715049064822216384312295194155724000741608932927736837797466060912535907587776402946965051571876019793262868944904955323700974330398595888322549620610221705680233648614432061372718741214550235242051174617137260568633605742689111113743635543595226910857771552126217105969150504206407204427195138722842761380780752450914554022427602504658811996163806108475572198767674911417923214185046449290750078740523395619338726517977175944355701780573606003814273271520204338705756585217465833469749914542708351894884590890467832149319371396753752846636482679179557353850874637312427993440810850024205893030411171935642549679760585116008396433029434332657276576347875817278474063396387845259769104605344741031049363766619267804915057754482463415731771245479455157930741454392066370451439888452792317655465987651531599634445527820803050263848801646715928028526222945248545097582275925625362546629733370227532863084122300452224264315719852427683854731297319450850277986019003575552518269167669472176368850496614871703335875841801872105482144205334861856129331518161183141817074110056610648846202439774707810420128757991775623934480928345525604333458984177900273819610281183545726766613165946392457333762905727670455527093694298818353897450910730727530240810877624410776183700362809570240636545491920142575685095705538954402647376169512874385008748375319927096370409039402953358169544170441697666227859752445427318544687803088272259506012987126342072259606695316726545257200913749356668503450467978875886558376139077377837960827284457967283258326013869720842125039544143632658056799143866689649104329537420382504186690759746864651568099162523721069637407606102608162844865365788018617263088202078058122493979981403985286308201253773825683201869419516358031999586313190047732868170750004244653175607940992695794654382016557328874386376548667072166157498286989083706246895865350529348413150971674029569893393946458793495457010592237817334141102239855407625333896006608296040533635804152305978837949256112287923525592060959237682781788960600215972454078622215242950072484373895836946905796936815444701588949251902259902291894705844667129738082317416521678176439818304247108170996711691329335484754718078399354471437104888603377985436486616669347810677445765208312691402698161109564386089321373799746535552975859474373517627430198727104065773198504794476296896642326522058414867972278976228526462195574374756589707821912576401728514756312677982335174180711793025087560892087673066499943087282852922834873318419749589939248286146927153819053487554295983230679148166991370591462740163249505331651985149744979838890061554902934227105065983759910347764271361902083420683795901389144051413647877762631565601702878255274895100824176642411332631220538526089950210373199617030571746321366654996264769057259837918785921617564)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [281815159004980933183323050761953779808,111085747517962432178375463102555456231118549840726582411829346,317618740827749517847076151343322163489963219025254687894250725484,2592645885283025596789679687326292422861318431979219488959605697795795417701612142997103046099434077861955402401996447853,21238955092238545688901055998576991603146641294186217292141352439920750229393095463329527956715789312828108951701933063774535,8151539913789796376506343756,366887292782708737477606301156369899854,165313861891755362774515207196086989182886850292417179001167,2592645885283025625909095799594270032601569329976228530950715285854598185952090884597008615093901352211622480826777837944,32453885830527166342785341260571008,8609122225337674333951574607970674652257198472,34400957517845468795921689612591498,34400957528725801172453352184947094,367552068663488640325878106104172781976,8615833542823565050775151002,8369199392273023774923530652,4331966777151479587148907540714623181215,123125231877737226656,3021878244745361314858859978197099522040225,2967430405310508553880243159746167185711525,86238410063006605020699875495496520459366093431206,8451637450077722649916711343,69235817621356081910089396625848,70580937397474190655024633323966,8533844848983805534307721668,70580937397621764607614309736906,265863530837507261644136817027384254923,1344001663643647761019131606672297833674544067019383248,6302384993566182662737658610042236720600201913707849949653,302790409756199321482582093226342298154254311897,22068222383337875112896821497045470,20718692245277743365049698848205203801461314410409730533,29856974723800044570495403303641574,80553924677041616943078183348073366783196692958853518541103592,29856974723800339592255804840255978,528804429267223776993679060678844907,27941653058685646477376584954741949393859419466962894644941569222855467501,3644650234838314113696827482607,1116259766574156645925005290858644043211248,659898153056634926764460675364199457749967191645405302810138288626,2967430406040942752696154964602677319803379,8507037007568299095548764660,2439314832576714661781899693642702051615221,13364845814587690340936718302864637510997961252926511751675,578199712603116866558250497722917372,308767020358440864286516362619222126234102243839]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1322114935415888391935522105745577086336560374140940635408295461159554906053168356143971756446549003271544429330608239105960538601694693692904156136409123685024775577248598245330510105227340186423730486693967585393643055089935606111514292396677902522339009268624914396388170126993206550521529392248430522578317303682707743639127319433652074799908864903175230388899335086651728933637391248900774101432970602240808740937981275176627129026625261133943328677109101952938476648327024987315652012426216789086292218505766013611634332232394914106193623521088695689715744462629117898916683091408528048947024099994205849427336266073363646950776867695604533946937650734788505887951483964921458988506933009636410521537638665568323808590212405000759682308915376617981777426780157403468294105042406452360444403483347612352594050805381872696516547978673665898469166137744211424799373187227713837932097324536728951118349651885837310791270042789570949731920356814663202548071649383605679054847335864172380428548006773707306482296615051918145423675583824859220965829958315512206031179199127188156703200223451007789188860506367513365551439615528238836939174511117992871312984156150464629481635867553952502773668377334838357641749828945634703122061784847227985539521821630701666445784392957038881144633566469890743725463957392278910514717527505255940955309669702009500555075162346844656995810154301025949477734468128816565450921535595788349927000513211712682134162867147541261029358551093283548322929125232445451208786606532827476815535630048998224158088309245402427229973114744430756489600962024209412117885102246002173391267622179220471834931744273035384308360965755026590318332706405780297573869315739448697764040108593050289583246649289368703309627312597968337249493107461261010842141068505586473177517243780109060162034987620728387702720124410547388598560838370027205892705872325338115050345087453018005449304263766173703774253297977477636024415662435554163562375527910620534732372918644768891632578037534769438676632400990451557686325489179719757509201887318681272750020722660510464263860998315259365074496977968781288628454983154842749715722718546386164489781732357823503274588203165566735237573635891687716873502522908375996273220091703836993440162083257297829505208036436516523670295158390112268301014701238895941574011697486732822026471337899620420373827260055381911643946456535343020399554483322288834191352983665406064019479559683806813155063162349632486870745498274902997610639480856877552971007275157724257447716782954754021516227408424695892958379683344043468561284062777604284272389350154577876900662666768808036623786086142977399856729140536112862879601759243962840043505422792541938198562530445495253595263834985603376224645704645088523995005569459381257018559132472307505748909973231546041398982867182491817795175145171119241998966265468674905613874801063003848953939173170705467860443907657023426414935234426303016711547574011771468475708164410143015968217296965537669531459256788)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1040427868504862787210625373848663235378032409620052068595812050348706594015283442523863611492839341560472904245787,4736724327786591513478630894235364532764,8615837084598515163938791965,37212286064288032692953225855205247503409696,1057562835188780674441307017817150423672545497326823007901685238684154002894446078111069121418692661719155748217381,8451637450077652281172533798,6302384999046813802728545526911238257317093093615665521225,4601143073355558255924246935057416069829,2497266305552110165917420495691206671010538245432011,29856974733472189069246165207655116,244591987919657471765626490882205590222,2047259024915835941527102356384795412046543,34401264523347696187571032771797712,266529037053454400644929269568729817810,244591987919657471617944412317443072723,2047259024915835941527102356384795412046548,11107018054345552216776988637405097132108653269,38803245693227757678422257596473444929020630,367550365178822037176870511019734180567,24309140885626566414948164072607541318466511576,572763808951891156921604470799704797,588906808039405013544253423753641416508098711323483737281230815335596277582227211168620626404479393483888100469673339861967589,20721706229928632769135362788909023146341698472265556710,37572784662474171685115251878290853731345127,8369199392273023790761222888,8690643625126546086473614837816727915701732173315048761755911840822932363088431828680511532144014382901586855697949417,294861819739838949280120990842162060450134336234,8424813521750158885031617260,2945653000470262980729182219026523562549997,3005542697048348150298736149934514767766254,1071090440465557953833950426054656960484257689172775294399839029018651913604234064321275174866781288850245774582512,8663554745866520402525688642139458066326178715678047523880702919802457318685818190448459570697084346395035056044352241,307796251955655624590785868737170799366794748658,37572784662474458887204366086505833429836534,38312214258677607993025849657743033727034103,570911811031785120832593610996786048,68560266232704719419555097453472,2592645885283025596789679687326292422861318441025807784897730953279936336718808417929253805247143867109608248539894358990,2592645885283025596789679687326297893538350583972033212006736145291563368877191355685987369224177177067871292669336593360,169752217435575895281917389824485419583244422561949163070417,1263266402031103662960436144675781769176019,173989520115618167937090006629073794530360667253138038142304431694450584097424049762821399401463482718747982421707159287512540123,21315133724652352347129906260093862843574180035240828483876929162290921303203703744666246956635677247967804240604384663372831597755178372290421747,20721706229928790704683157710390117919564266482548777972,21315216712190537522342241619688952264379892152477515933981079698111367541963911053663427902404377206962349963702698653491890672439390766020797439]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 67521913118938333390337279205731994127111274762789932839937377221553486298130352732836938765423522426027858873392430438372179685937314715095083030531801651393158947840613913492859569394611844682725777286478829670175320160322101447051392149249614171853097370584871056244842899163433680839201455873407501066640920672520609436615374584388202885184859014031705928102039481640929410232963194781805994813298132947731208739820854688123567723947949162799360239422045174471948163344931890518507909401785731237021155836023863158491970405842351681517432581328710249395751779334404034270874301298348308439082930108248307905455948552231307773832378114829557523932840175147162551644461083199060290283198049685052478460767598383928932094871383272767820369278643027391886846384876158938405216786733124660595704001151281440883958322359042503413510047894888992990331284004730748320111213950515088401709811207732712693195317111325959666350249646869075645930741010609618866450902280044473298240993645176194016940454104500716067258125849183359758352889777765490501420811479316213586076147777115911035950131639949294770282071128943509647911548136039021665365293586125492802734474810275940962856111376390980210578042749688771117662273298048725609377769021690855925464692378441410251812764556509350705546741160329153681831091932547183929125213885129741132026935737142691102285361699039518192995788066637207147703647117741422572240414114234457361987680295575985995190429261124077454298469197870583813222467400392112310073391599082311730223533185094569306826347045605242309184907875003052157786457562785153666463947454792206996021275221377216603804106115530451988248505413204180836090133198648167244458669724360010393914518486047342096961687192655378449684369892100547327637447756190199786637001407225319562779321176551162231463793085470165657620823953339096498135698974167659563866682942498964406443879158789614035859404192080626215995596921156488277022471116757865379592192318442796872923335747414286184854715102966909294276708079672076961703474819001630669122747023542424427636908880219216685695669423538521203574698999701439106307547348822921231054751375511747456895434303653299637482849683884919285453260543109425788480785165356904244267026179478627995932980384679705919774391613227742240239993877618470810785826540507127140319740472726811667920116385851244644512971169055089144997711022054779820367548566908621765268382900250223891850478674942147524144131607193911788696529467537141973450031142997542990279980307966112313304752842253961694987244645028218138722420810912778020595161318740577017501555047437181858291033117195061798220074436242810489302290792136201142016199795913985147439903542560842074914071461902337010412990232937405650241858709091424814191296863478952879996838582489387611087427881617246984476698342998011941827288247589525354189911317855631867831171872200749651284821145720188116109369929145092003932198694056503668177800773930052481566799201566039904199917673218737368301456089005556488550452103477239535260380857826)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [34401264547526950503678560564978826,316485093418338085545615196206822805525063285153713316523389367406713307824903826049451045523703363404177167930729880,4199373111055454801342875608474,8523185098791835952829443009601334282279655651854157989215310955268720134548924366777184197547318326538523448195523995,8577362857311878361746326689739031751261640293351047978383739858699558001984733031367878813647785085544632561682195868,29856974738309073029397391865193885,2521466940747445184735869475533181681845990113256875,1038482426398829167846828,547040583436076213825591838753269165,36347989610424589054654002088650158,4199335635830786269336103495087,69691383182590831029883487757744,291121621600943313329644225852143150513,38803245693227757678421519726710496546956722,136262178536884356192017247419265721779,2047259024915835941528430521958102499763636,29856974733472189069246165207655861,29856974740725743986883362721015222,1050918240397635589228058185174552110179767,32453915548341516769867291525785016,126764632968600561081,4536115777825355249546074105276,2923821084786264716932543426334345320834494,4199373110760162767775937897920,1418091169582039409928548639903269593411019219286009037665969602,8533844848983805534306936260,93025709043655674522577036281909196762384581065792955616323770612819399,71879662701204279217014608219776624610040914954780966670839559354116492674949205433121557167814777404799793579648895526346,583287600305674964721934190460553186610275753931447964239724608863394418176055445723995827246319794824415759616506201012020688,71879662700903372198596710837453284908577281148148457344260680267589910937441434920333113289279990358971513440995098338773,71879662700903225407960857724844030527791423403650049734438759823871890522759674355916489776980038877849372578296086242778,4823762508560814322499177916374481701349525561457179658686478625999839313969840563434547510425023370095513775863206594428822201825,1345414787388496901539941119064634076706840930715191745078994403,308777484752366908594428822798686477779825960420,173989520246751739699170450083494089534789073377557160278731745895015227047951217283019632963683980073526618566786898373665465831,1425322149861400342225984953132952294354089985395218887341162614164128490351584918994874649079993134753332080276561337648927146616306,4823762508591078758699046946709194149690644219616917911084834661695681095560222260928247947677658452457748991604767839542893979124,588838196847034142652146343061026388802325687378156937115315626666053211414306652041346830968708606102234426550594509052421622,4762839590477086539975267318148224249449776379375959052505499616875408390971206635672304958182203244856507549701980929160929977847,4671455213351532425961512790802806161720205344459334251513812818641938480724235853361070553725934606921944354725361321964516517370,1041851299204824881276415]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1713961443575365540854644583495308547338872384603673986867658718854276024967936038377436986402178178664582584717380051051940414406101455556477610119868051049013632365382496755557421447944515970357003169126966279975921461018122408891198089035013825439830679178590674264076950869519887592706530960511347879896470487081884215634425500645504818072602515126891238148633542572913165907572142442948872780099543943687169828864269613619680776544948947220707819050136006152640124492740824133664056682576279365413358734845898764030814109646980756455541858800826673234282330054037952231665541235428808708188435031274832822515442794157167822508798955406134116454409005377436110304933273356999813410254766746693859461381670842809676189954301557535625587026889781777437349675387517048044619801420203387446253935055152481524457904816675090412049225892397813078421256007192795504625826144258739523712837077091410951872563222553443913653249590776051589067966658492582691073723771907034888346400283388538162378619286946239682290090540674562266699275461665115517053451756868049920405122341493728471339344141037701610436054513561913630571035738798898485674703019614653522842139278183746664920532808444173142832922577700209416712169150271585839555501587613869966862807653230989062118591215210471212727178515933303839803942949266809368853905311722899375955974156231821843815184069537752373559930266667264381118178592521648446842269731662186254567766219441720263003050874842946990549599599044202862641184475585555858588848946536880894076093488123523530611829086876009334002635553602331622147924324954826951589568882359650229899082608920367551193240577083612127550124691874575381784667647517044302493904037565186467271913837643661316937107205303136763687291799786920293052426733771915512629428573842651431526444794563301246891607907525504749464175089226293492024338843324653739103009632155502068740805917697114944367991630660481576298409268197982710962206208327186098598581393161543938485514214466490052656542018950927696011178332982994242093209156721281498223155980142650783683314585962382640065528613531962163868338568031269548833441023409052275669700039901412528810712328024148068732588472485740968497103880968823517288243094083770093190553324844582410070692293412877812975305292702563840799467644528929225614004146873259257297279730822758566188790240416599777122033662822430992901088825011694067704434011984260812267382588140505556601042003906319585603056165182592698443851698156653105733997223428769660361773447883611048846138671769975935376066846689911866913377486377986952074164789738920401381416409947169042575981964406323032510615106913854245886313256244212313533207069243048221256142218723832318036757723048502361943691029689905096352643292552161323191576212547492027808658868424776778507337596024847453893703901853805474734164328343209259192417467412778430653112712149856864951462956026896348188555504715540302088131898561526927312)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4333296491816156267204589899934207157762,20048215946388274338648953699853770655757282724777403912,21238955111941954098423771583736846686565380789525506621775127938210665444131833540344046747419522809048260794713642769688078,71887843543342032521951158961817123960635264914655171791724521402343405599864051820458457144656654217335985195183727814159,588838196845801326891256040332777349701382339477478047715820037489647085889142930618179016026744440833484542513326061854500372,71887704405007651503946440601456770328499015726825872960615975209932321857159046220933485588028941654977628596778637043229,35498353562520027586880086553607694312384030,5659075006994807864636211770938669909159824089407962237171780759963881426409061126244498910103094807967688019934812677668,737268005475826293978226111808076953427537776096138680070784689709,71879662700903225407960857724844030527791423403650049734438759020304719836075994863149450330290757561200918510033413711426,2967427747260402916223941404964564476470852,588838196845802529345058420535390029115447895618036064065285078549420888022120355109199874706267494247371715514902014205208137,588838196845802529601936989955625540757379999243853362741592256008025483298656413993408388728896372531151623854689006741726796,329669233399483757972621903179025917519,2967430405716394486055687212578685037160017,4823762508560804470795064920716479414973567110545021646378559488772975043829064488788046413193939005402434591320422830741137761877,560908582164411219236296927725274531793194763173936258613405450388592573080461717888738713251262597313334474820303318094554712,560974005893323295350210294188207332443882804460320274016644042555081919069386447636493274797639485620504118270927660852029017,368943354017554176648773764804313430558150406754404929452313908330492637246136664057869065130253907912096611038361771801921562202,4580747757537991202111882463059470193431815170077960171769074586862933514564718593389964394934277775375832627274564110187516503643,375035645825925107736714616283143448461208984312603745169241231627741561018170509420994008893666323977252011648384387072053585500,25440780672496267894085932880556514950274843199571345416379695481872342072807355723864938139741351721673856883786938777325107905973823069,564775319799793295441864087451818141205259349797282968767235101002224428054709801953850109286919718521299464855993917607355998,2592645885283025596785851731518801942353216531978681466608035762732733416646553273366750126435789751290376913881678325343,70285930354271461512782595110873421636603558109638263347613586448689848744969540762122495711743920552314057128078443914848,371651039265719034910080809906015660737287552335826625326503829795936603367040595330369040136214981718832344642816267477535794785,5578379698304591971209464296813575788087020783382049002395822655071986188221034838912322492813090500735316045810664318562,4626633635560179761584509775149356829723616086754538784030615291750538649284648496108019519772258642935776957306776205203414820453,310487140356222560425637281091719212235594886202995065380910464854474375168114941808834218651772355501318348368887033343934858902512969318,2592645887687988288074752839185657979171955756682835847619421193394084536491665799757334494363220644663333107488390227559,71879662700903225407960858091999402859612409793600725113303449949821315643824141753694617785450310724631214345926733833837,4823762508560787231064189718379907465901402853561968291222128776824270474161328313773768454002048882177425878077567087038745912956,39516262470129968996877842172968201960664292176379644241688060215857228393500254213174896470748184695685055251528139182264751088576142,334986307780572511162164447979157333647,233962301564917945138891001122389862033,71879662700903225407960857724844030527791423403650049734438759020304683916019458739610521951053081996043771322814320191212,2836760639152245844197414801101910550423277,547203734058751621916534373034403569,570245997723573631058304554464709529988583843834273488966020834457701835279335015351572291228943909678415364000830356671538939,4671455213381805481500525659738443702114179780661947518161651579264455791646005484776932818193270424427070667511386528584631953156,244591987919657472651088220817162938117,69610107143990921760046942683680362547434551249300963008547465143762428058428189921434590597849367297022077501714978678534,69610107143991196979880861492261755845941987499733858596346165337497276569088916352179721216026335699248450716797365233415,570245997723576637192810504971241228523747734185668529839683437110551157515614892477316308574633816958333791566036537136228109,362233777308130038105880238570134939407,762068185670480891868164426596061123648048096508855248203719225346335024916,294727530660032748601333606231212871452029200150,290802512384164065991721669342482283170977916695,19515430274067344675465523770078930701106212516487341848,68470285908741603910680776943058806399203097417328176355908170655192837451014022528427317718210197449965223378818791745307,22068222383337875347116988274517788,588838196849496918786504754236962176475908718214955799692972981164023301504178091744572904315616389668356258820415665171703581,8690643625126512489481628930026944640951244543753636137554091202236764452077787511875694829130579218011951617154328351,364227619351339521777240319004015732513,244588337076025294740854818156374828834,2003697565037893440706377970174856447567651,1431755165335239536837074561094040384232651804668874226016888632,37897023368763413118884048491285642529018394394053391200052251699570488361881562667847782882066106297576216168120305576703289624471353,173989520327463055905672470205689452824513991434099142986298383801846412533030383172005691458137288644964311081493557279232993136,173989520327463055905672470205689419408972851582339280779112364998517345253175404581162210075251747307704057987957060823947519875,173989520327463055905672470208970562535270563170198158282473928144638701350177334585541060325428073699045882223888985806245832663,95651750355607172577674613815537738324395567583354000157936548070471253692614568617771030736100768083170970698886772011736847151596757428223]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 50905972736295020104764160423436287023322295515904285560597971936994324314787262514510641343816813005262135621270618015515137467655762435723811144952718664648994125518794262590510463484008352408286101590883224838730576537445408427781708751287761626198781082762905239723780658488483718695063173431961844242927903383819994820951972285650915087138214163295930597882289437272032004946915532584469198101122493816203808086448045492776804651602434970013216383940508392946517996039699682836179918332227722237027366155675407781360934101508129583487600642423026662262580273568654227553840893119141136564070689307842254979463667516493882845917984645682554840921747761578988818711139608783049550924784623071169788214711743577049505851372075316387851883993731428319985307897275653056712913943655441345578540777530384256224729156908298830604148619765466981415412530736884216768081573824122089496287716439924819275218089625060467543874432566681037219117028895991007615134210669754385381667433543616969743642314582876731569385418845684675268675844190069447989293769526137379992241507904765553184603109440787477688175935188945623035048886724415261716810143545953547687184465205964002455299642996146523808891035766144476611829657974637601690927647269277785833683987335287791774898720531688174729439897175277678338608729568300099563079394510181877188087836379457401556661937038692485185535598901377463282859795644134255194314511242156049466989546512307587400765806127305541425094521904733002507496190343429611694897421254471999524318800835393592230308051895249659538725810761866841944938216909776991002722777594606070029658676846284648748315533435752105281001883623692281074504452688302220467758040920283832131009966360738468987435477144389215428458076424159087011829058611610346584044874521309819323757087147844607499992149467062116442909312419384130706946729680445588658210291904240313546879820736634547255895113432843802641997769597655538994972422930977446462473667522636982169107097538789876894817268110497812209874947442766434984008830041731429885470356752582005647679851509236313615162682086026041496627515679734436854333473472188520805470258389584585553444586144592627378192675629644601149607634384691723651542524953842605883477955559935280215369049335859318656023999044358557486761713943039914181001002557881452908907573834035751773561249096813374976730459078962198031847286016137032520339817766321312875579378243637395196102759916120696405222857159702771973865864277539701780595828469767285310165817103648356619928235410876933122827062893499712042849207296117313065013751079744501321607007444880336596215364696282727844371826325676889173421887227066888255432273883554141221446383901719081901355433150428209261464888709005303158411433990378775053344095818100378393526935743701413312652824609318484609771800065447520799467235719365346744956934790902266469781531751270563477417965376877373891134832961597836295322630900429402199905320226646322033262552002094429395740215960640626149819938257134009570850441348619536237860733482231354622517)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1121974037020120944487177501538404986797842754112897657070570341768843794052602565753862030131468232772811967282894814448198343489743085883205841,587020292931629195391215355912572793659393503015887165779031400290639204468236292877630484789541592311341418571171504853199103,71879662700903225407960857925125415678291309606489654318807190996485024834710644101581992174339394648018671375382820792576,588838196849496768039420998011793828808584663240974420819719715437295422430865967497096224074571492760428868144565059953207553,8589247504806682855256205570,587020292932860959005028575963936268442797574500005163762282837542534923524788669375420012967947874120695953816786104771258627,21238955109477374668633723588984620899271696748967018652656426766698055033853264830398167135716774722366933651100156238604550,38313243082525767351176026633343068502337799,173989768263812554190131352266060630272184099929069615022273233289137936956365205093621776773739266656178783509243608584926898440,38313243082525767351178093281168873294506249,8774372888330600490358228542453201246342885126316035970561469647719294402926911245163010848364740895703278409071307018,21238985383766180546098026671085557819366314166711215489571007253241531954182999670687911782437749542095907373995477455448331,37901413880889346502770309109060117315381578938533250379426638842898714304805130310716125147176278264767678489646111856894552620247450,316485093418338085545147916445166252728664127438803889966801240567948929868524423345088105519656457100347012284525002,570911791224741243513593725497485772,21238955102089498506809755455539150140340758107475856446122411229714682753937359032857558405040984329906526557327380952754639,310487639436767502172312005206162261098115012642338903111164206129084886454800818321532431209913299749350047494235451806985663932629363153,16718715980949067900007932944925684350789828862574827866322686387653970280212352713229228542478812111106834790233828597953102424339229138,173989520277012480458001410118524192074765611489245522032216460626199108342915353565991949392939400855971576122577243325935495642,8358189197844434071128024529181982899470884243659083931293277476638441174630779797341886957604987742292645693486115291,1425322150109286239911947551690950181476479889319899316487919233206713905643080351398900167057197836348139713694868739290336319351268,11196329936132211648225478763021185249003874798,21238955111940000055908375258608954981162908947870921282900391042168886923293850133482950924104436391728486562822347429095928,8301548813937117007260373409038026454626082118457789851708101804869837949584252557087978949863590676058986165750049275,20629219020924842028291663932278191607024732685162458951411517719104887647984028858728606201174760388400904768145048614905886222521743195647355391]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3436172534050809788541992173422485767117624454910100011797664715218933119346536386421934896015342560261519777581814727115351812949646342307161011912978534915254165218740460197088797842387965396717645073119305697072299516927104298668381002559573816616991218021001553353683900054839755268343032213304567922232721514241503740931809581101181544636469105500066151817243709166255512807409618544859424031988393349231657480072911660802335819232672017239178474631640463859093658425336748518042295448620220211367104396910654346862167920741549215883787639682091719484881521738082496222886073984972146089069684021583472354871935942212235692047047380360673278575766549544123875073895760811545267795259068727157373032472319087667264968596499623578188545322111735998856151774423885959561850311697003633879927947868712294222900681112936554060930105552895993783919976143561017065119922197905360508356132311205488492756865398146298112784995068377808502851732834068629212883357387563970599324917919651990220264631387404540989031829385572556457033327117765483073458059009391393539109786420265177072744751279667188084220586104816939830508186457609240881062796387075830596733909371447530749289641778214861709341689201302467427264677475030238503157797446930933780922848693777635012879035396196974062727567689080907381590102085863653843494753300787109042138653698637414601884618168168253191711373747495827033253621432656955357958102886534819365482882735111243230003807144574716593605906120476127991765742616437112636959520023264515470322410100973395238116652510488879006520713912634746203894854329116915239949534164319709814129253810615781265145278481677281251751489370962227720087329323084185931752947706378998923214680740653381702510425047119055730249087056454539480429284815709073778500841921372839103659966550731581030671787409262063341283462396209144652823743329034647653293644924538380679663138625725647239648045904154661762724214614527691791073618031846209232997246180252368729732929204486690747540376580559470022482783168352741756507321664239400690386812924628717903321555242034579602331361911353282897678701111255586825268701298902148455315969061716955463406790855304104075791490222428697187270160732523585249962297132977406006975388494950843002863488486650378550891651225475147425224646212062683475838300872597416678212003281173850706857235740501620915577899797666821262150138932963215805371387491844758511199146164316078678182111469254168359942575781547433343369784742598276672292849786840043185906971914185791185898219296318505387403125399428415515025711243262977974791830110974595843918548213696186049812128292335096048857687644092125290933544060527226204329526368942041400214411245183161949916993069187054896743078373448933326080053530766591163105370906183087229961736507740738607747817789081542750564323393188797334380408478382154866995628358620824050231494675917303142082829303943799619592976526123508453068033793250)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [316485093711912632821625102439655515035639130454447735305105126146727142740242261039251236370172923576537953886907315,290802572281171884831538765165639878034843610037,69610107143990921760046942683680362547434551249300963008547465143762428058428189921434590597849367297022077501714978679734,66654641463211746308578958775244186188327409338472167782695471728554467243344756634850768811103495626201283537536377007033,173989520115618166283440759244164176585925507889306244500413420003213471714740834643717312675859203298096487152459212582801222589,2592648351515829365109906219305079795795100005882566196740042986893506643636539175775033745371695486204103877321925176258,690805054564795881913600069694661550588648729996948418752214257006000253658494469926992083568476189314430927997348803,21726843393599565448110809529236855733392131864201684695262839251946140067825965444414945987228339822871884597215971565601280767042357382128708607]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 27617617787398241930256017423700389906554344572471211070107490938184554715957381260207464082824730413732195516885632037335637152452627946290483206821888741162057649420154172819832636128337469561631885493524343787064761648172390235509914406508638203271202264890984837435543671471727239811462009598725322267885702934077159468639699364699792497129452768935838673360472637419674725804654692842538972872555699474947492951229179984136506345191923445562388028905290707903417157533978329899552185299609443656964278551011776915177904552925997367399697056267859960726602193293470403787571843281842691251338184274000933177443472798009190635736070405054134981534069964620924546694220880063853597583782895777338748947365478568943403185677136533334079612492557055746634787068183093531101993570283085255841335047618635318757154267945026772288739887623624845570832669928403150358472023134261031232541957831182518167883418738966879767196786231504536364387664633651573453945984888230228008915946613449635553384690233631536683485199086885922920603210820690398163621396125228514356809800838051701807186466189950606343328384655082249334307686906453654116275786442901692145140263609063265658199999991503534876286144243103320802853704067271777342838204343390380313500660932305622735796789316745128783267504291723262403460022342604506060093309635837530922031355305629941995464432084273002735682105744143140793133079094705793638934408137697597125425750509426825660520111114564683691069397882903378584853144426812269442787834942820234893334083434168192240378949517320698691122668592674802493241975836989023338547555890765710759757102688133892298082424634988509995697153918442664653754487346646994095082203936540470195928234831065620037478725360664623406006506539862153714150550089754075364529948222735535437703969407618403499932133483882175209314687717617580730271135935855520632202031402403732612061639354249994741618283809883850506053137920370342327915923213363519207323382262788123808453997466513778309521102365786471285793347279166137695678336703804956362905386322038021553598631925147229249761508942911756922086101156760790330330248123041437549030098402550132727313656291960475450221431383870680397458151134592820277503892534476900041206814725242212827997132195784877851799850857197545204999458375418778390685091643657620646147202452418536865561690657458194153881286895509244000233658476595945993834789287383281516233801606778879098124651566908773146663818484286616782977566600770439611017546728250310694187863329668750061468655027232329618584576877782015436998937154006771362548480941892353697247241211985684669923066131168586370106894913141878098616881263183750071076864587175058560385107799459174284623954246302417362172453428432773437948502308448438919124105503727566971395140891621040183951015676488768168251317892122585512229968472256587453983687485409)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [671104051466598642307460549644589743686108860361715695418240110303877392772745864621284950441033731494027614002195598,69610107143991050195969438127685012753404688166169647616186858567505357363403195589115651552998619218061051668753425738899,69610107143990921760046942683680362547434551249300963008547465143762428058428189921434590597849367297022077501714978679967,8151566181430924388969852071,546263715117121906719901433453178893463506930390805940318086841792392545539340333603403025446382923827797066219852168878468267,564709653984955148680270442933713690055220014473483102741913546314589837291241876672526292680130838625001733258492478515948716,45780718484609998503016920933000888864632893556478843358997862612149785880099294439542608947526444431552488018967534453763246,379097173698181015219793103800721911201195374258989399325827132764419405520621791931507518226718732310733191241943742839244565680,8153984328218058826672090289,45367558504116093128671973865480406964740140629626167596944957115103282260576599848401865691001622378522743511451894854823090,24755193895236041968161773190283774363045833912,680954553015697262110530309669625647137378795179332057085227183654938823215620167274138517004754960404229270999772345,2447661063330052499917770501199983807378297463876797,564774613715842256052796603411786702004031783754745192701809676059736140597114958403263389675535055910804088139609723109485759,173989520115618166283220560973019288190978123506412358384349527599681216440668959081946910650629274254059040953447392580984745152,690805054564795881913600069694661550588648729996948418752214257006000253658494469926992083568476189314430927997349063,38268561107775733452260611864295655364472643928864118273760993922815760878177623654242062340640374798481518514632733499331194772368584,4671455213351541045300583237448019571484689576233559598981190053488962834673034826513563534807678136952770520018941688653551873236,265863530837507263562868427665936133337,4474471111547520515355580900260319772792711074165675787067290326565379109198387499415637572175294348647118682933170293231115676912,368879349547960068857082329375143505152,8136552912989715125558954928618675071817310710262715793786068326239558989666107987652681709921260091813108411040640262,8244908430029799943392722288894070009781279993256495772122926133101234724537725316834070942122193609825326638013984007,68942051055084090269843147226330137033532990907446998835212037116708484825922491612122598063775820711740179670058414484749,69610107143990903405333585015075758372618830421671240006364937320220157282571695770864459150569774211447583971742197067088,69610107143991160283903005651117570072807662666342805851306338644999296767667486161413703800269406578951600954786380361093,69610107143991288719825501095122220278777799583211490458945732068742226072642491829094764755418658499990575121824827420071,8301548813937117007260373409038026454626082118457789851708101804869837949584252557087978949863590676058986165750050219,69610107143990903405333585415605928140704036849044129544128880040404020231608601952899681171391122799043261167793843842479,69610107143990903405333585015075758372618830421671240006364937320220169255193108785621165075155923823238080993141589126610,69610107143990903405333585015079840401864713594769801397700127258142201732224884480320473738433962876976471324601884978643,570245997723574382591931042091342454628342816690684028640314914498654753595806253873290239454128683257001562368979589723696602,69618121759216069480114709449848429324591931752526314787547569295396052864187088985383728504439520280687663769980221107677,1425322148787144018192142835490974008860492787764530039884591771808354716262931347684224455562257890197499263273564447073802729401823,2568172745987727841970656021463943357550352208170168881441992863152583776691156582794577605057050997398265552973419187621731253419059424898531,4671976373411459999578445205007865236737785994459383373747076173400798756190612994563971032764254657588286035940376849979319365119]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3427120786950636424641235669751133364156860832232288388221767221534083753506682781495644736640023071573626935287951894473295810822198614325879727742593981529952804868469883110139977104085000431045875971991311463825897982619565891381869489438178737262699736454011795158871482872466662419234340694280013043000167128047985738308351732466871664082298995765977630404764179675479857526567086350957310060014088502545291403097224648176443211956531789653262000196183422534007018392625582084217425079691236495781137913935808994805648093290669521759258636586271807534974913335381176106691093697475220836222301310876716399613918521469084576180061791510371130655606278246010925727442114767492055208455303881170629700853991958543491238496754021473790702304724137560658857627859871798591844171992427183179110359294969163042870792820930025535268177028933099266068598814763922365508510482510322364482830089351360708673099336550245412884093322945430045475843463775741705068366810925036929916311661543269461069828905765314436495604862874497894250472379804327519293692971086130012671524892741595245787296329860707833931087891509210962776646716718940179311240585826455176625100138655904001635880768919475439089472797773503108371916950067316620882378433461247347442324899989920278231777918068304483419102833186053257045625946468332470100072047184906101641568407061136352258966872250865491574302404656726846108397455574343050617566484149853708412694436814576619248194399445191757391840122523990987721577530434403438837611606419084655507952384211651336077064773824245349694204237170865021158677581667290097585965785447544098113410222152921202541738478965539229557980281188712792920103267383956399257249192595694502242070045422695828524332502139421449277207299238513557263709437683999319793967295400340760814088659932136950665578433888947419357307877824142560407934492014209518784481256177025088562528568158383023087545241226559114789015358926513627209599387545827243096127548870520062392894622518627159174354579788136650983780939443625707430298084200425004231949447643463282873650107641366879219548021239110234997609034820765390197835360928327077919484788157653590611195073939489666655213074300851821706634772389292952075359934096356322308619771714292398031769275968316461640763629560217797688718865797534627581217658583713655989941807348200846137564302306178800455674012621422211681457351870688263005624684843421694159572900284740988795441788075020218773251029706187937752593287105633853568207347286783912338547614111361480462574556523712988477169913648480477227533261591813335866224772045884286758518950943878949492013900966558063265815155913341012811828802888895502080325332958086885962558621006247248089789267079350238148331761289640702025124348504296295942454088278635216884580724733693693375279984507958093565390147393096084972591491432106488510227972205086666192877785211048103178050040662843990801785118786787198285405409757650988640444755701724012412989009921496281357539724980932752186664334609729883331103208827699477924622872219485287400578083508679372536540559841757062348333542681120709584954826214081864)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [38633434255168223333147939018821068344550911601056854745738262817443851933996395635728287525011986539731042283166]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 159 s15 11776 (Replay.Compact.unpack 159 11776 97734544995484768122007705266937960702908816515274576596507703639066036084680269554170925912528398385804165916777752148894947295267180826831858144109118400914309607336132807742629762894067540753113675305620964873544431870266469531635454809810664640940436161591435792785662329959012927455075755468514424022305751522484614109781602272848030337734462495069035137126445841904170379530915229000322239204626599792831255326859483831723091755010087299527719957794612363876451356175421632428738190438976629477066787629908444641995870944867787203003964432572162564468140250628647094441013149920798029461209889827722803454385059006529417820752267172644168862804645046301646614118120274473738155195899500023515819024885230016027845084668791695014451113402581905999138080210983914798314893021904653451003459192131753983889691607251695253539291533124506230006846542565040575560630564727090988599910904492)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 235202681505938093380504814702532188382617557830648035753302835421679989031528 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))) 11934
  rw [show get s16 11934 = 235202681505938093380504814702532188382617557830648035753302835421679989031528 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 235202681505938093380504814702532188382617557830648035753302835421679989031528)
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
    (b78 : f 78 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 235202681505938093380504814702532188382617557830648035753302835421679989031528 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (235202681505938093380504814702532188382617557830648035753302835421679989031528 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=45 ∨ z.val=53 ∨ z.val=57 ∨ z.val=58 ∨ z.val=64 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=134 ∨ z.val=153 ∨ z.val=155 ∨ z.val=157 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=257 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b22,b26,b28,b29,b32,b49,b51,b61,b64,b65,b67,b76,b77,b78,b86,b90,b102,b112,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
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
