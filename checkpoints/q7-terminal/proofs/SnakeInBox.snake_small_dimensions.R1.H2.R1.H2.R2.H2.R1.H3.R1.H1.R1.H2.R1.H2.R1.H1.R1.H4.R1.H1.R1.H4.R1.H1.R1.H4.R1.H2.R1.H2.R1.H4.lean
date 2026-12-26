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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4522433)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4489617) (leaf 101716973625397)) (.fork (leaf 39729766433) (leaf 138003676356763))) (.fork (.fork (leaf 83022725570691) (leaf 1223161534459014884902751813742)) (.fork (leaf 466329117457) (leaf 66526426882121))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85214231748627) (.fork (leaf 16084282273381965851) (leaf 128108474212521))) (.fork (.fork (leaf 119307817394327) (leaf 56007327)) (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712)))) (.fork (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 56628540203047) (leaf 57842559))) (.fork (.fork (leaf 130303738880045) (leaf 141304224768221)) (.fork (leaf 62129454243881) (leaf 52615184480))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42548682827) (.fork (leaf 130306960629837) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 97318524526761) (leaf 1267728283010415679234809266304)) (.fork (leaf 136903762043033) (leaf 107211444477955)))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 69826572574799)) (.fork (leaf 139104396091565) (leaf 86322065858587))) (.fork (.fork (leaf 54516201) (leaf 132505178595529)) (.fork (leaf 931005867666333557036501762136) (leaf 72018749857795))))) :=
  ⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95119232770093) (.fork (leaf 138005018271867) (leaf 125908377247941))) (.fork (.fork (leaf 65427854876711) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 4473269)))) (.fork (.fork (.fork (leaf 52232641437727) (leaf 41206341687)) (.fork (leaf 4292977) (leaf 112706183602189))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 141304358904001)) (.fork (leaf 87421576536091) (leaf 59930162339885))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141303956250857) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661))) (.fork (.fork (leaf 103915996946589) (leaf 113811198713999)) (.fork (leaf 62127843434513) (leaf 140204310192311)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (.fork (leaf 43433863667727) (leaf 4407735)) (.fork (leaf 43219853397) (leaf 772530199529286403885239697432))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 827006209981051255051862458382) (leaf 138005018599635))) (.fork (.fork (leaf 106113677893777) (leaf 1074605100974805312646807699506)) (.fork (leaf 38118957065) (leaf 34636831121435)))) (.fork (.fork (.fork (leaf 4538825) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 4399639))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 58384713))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440491) (.fork (leaf 53332555800661) (leaf 139105066770555))) (.fork (.fork (leaf 4407763) (leaf 4391291)) (.fork (leaf 452503003883) (leaf 99516876496949)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 601)) (.fork (leaf 109412615250051) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4489629) (leaf 467537224469)) (.fork (leaf 67627146567755) (leaf 1208304440598833874761887842408))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 673)) (.fork (leaf 44535523155985) (leaf 140204444672183))) (.fork (.fork (leaf 4506029) (leaf 113812943986823)) (.fork (leaf 455724622579) (leaf 25840603766799)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4506097)) (.fork (leaf 106113677910161) (leaf 470893077275))) (.fork (.fork (leaf 132503030833321) (leaf 67626072629275)) (.fork (leaf 99509627953203) (leaf 136903762026649))))) :=
  ⟨⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107213323526147) (.fork (leaf 102815008776219) (leaf 141304358510783))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 132505178579145) (leaf 4489723)))) (.fork (.fork (.fork (leaf 4374829) (leaf 1158785629363652716748094996564)) (.fork (leaf 4325757) (leaf 119311307448517))) (.fork (.fork (leaf 51809779796) (leaf 56630687899719)) (.fork (leaf 4588005) (leaf 42145980485))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110511187370119) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 141304224686273) (leaf 62125695672337)) (.fork (leaf 119311441764505) (leaf 4456857)))) (.fork (.fork (.fork (leaf 56367819) (leaf 106115691307167)) (.fork (leaf 124801751244899) (leaf 62127843418129))) (.fork (.fork (leaf 100616656707719) (leaf 476933612333)) (.fork (leaf 118211661586583) (leaf 128108608430249))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 43756789853) (leaf 4407775))) (.fork (.fork (leaf 94018647187587) (leaf 53926305)) (.fork (leaf 139104664330421) (leaf 52228882915343)))) (.fork (.fork (.fork (leaf 4440523) (leaf 140203773452463)) (.fork (leaf 48453926946) (leaf 55530505183301))) (.fork (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)) (.fork (leaf 450892194535) (leaf 4374827))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4342099) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741))) (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 1153833264669805403740172337234) (leaf 49796268086)))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4506083)) (.fork (leaf 4538769) (leaf 4227337))) (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 109411004637315))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112706183635021) (.fork (leaf 4407791) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 136905372803241)) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)))) (.fork (.fork (.fork (leaf 44964896879) (leaf 44535523156041)) (.fork (leaf 4440533) (leaf 66527500754985))) (.fork (.fork (leaf 42682916941) (leaf 31339772813353)) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 88521357598865) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (.fork (leaf 67626206978075) (leaf 1129066605497276867736515969096)) (.fork (leaf 16480603444543774819) (leaf 817101480593356629586108497930)))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 120407060602907)) (.fork (leaf 56548065) (leaf 4374801))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 54663675)) (.fork (leaf 4276601) (leaf 72022507954179))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 4292909) (leaf 4243837))) (.fork (.fork (leaf 51407077454) (leaf 453979579121)) (.fork (leaf 42334217707533) (leaf 4571573)))) (.fork (.fork (.fork (leaf 623) (leaf 92918464454791)) (.fork (leaf 4358513) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 62125695672361) (leaf 4473321)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 113811198697607) (leaf 444985893593))) (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 141304358985951) (leaf 457201197817)))) (.fork (.fork (.fork (leaf 4522423) (leaf 647)) (.fork (leaf 55528894341157) (leaf 69826975162455))) (.fork (.fork (leaf 136905641205941) (leaf 106113677861009)) (.fork (leaf 57662313) (leaf 4473267))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 575) (.fork (leaf 99509896388629) (leaf 4530727))) (.fork (.fork (leaf 140203907735727) (leaf 464852542219)) (.fork (leaf 99515801968661) (leaf 54430859288579)))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4292907)) (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 58384725) (leaf 140204578660475)) (.fork (leaf 4522451) (leaf 117111747322053))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 50601672770) (leaf 99516339658901))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415)) (.fork (leaf 4972718) (leaf 911196409186092210184164016208)))) (.fork (.fork (.fork (leaf 4571549) (leaf 57105189)) (.fork (leaf 4407767) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 1208302022488926717672722595944)) (.fork (leaf 56187573) (leaf 138001260109979))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4325729) (.fork (leaf 45636067449) (leaf 69823216672815))) (.fork (.fork (leaf 113809185431687) (leaf 58022805)) (.fork (leaf 4235779) (leaf 4211071)))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 53823291506)) (.fork (leaf 641) (leaf 128106594902153))) (.fork (.fork (leaf 69827109511271) (leaf 4588017)) (.fork (leaf 88521223381137) (leaf 57613155))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 132503030833297) (leaf 4432411))) (.fork (.fork (leaf 4456905) (leaf 464449839883)) (.fork (leaf 4522431) (leaf 129207986053219)))) (.fork (.fork (.fork (leaf 137997098901619) (leaf 130303739076653)) (.fork (leaf 4588027) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 52212482138) (leaf 631)) (.fork (leaf 110511187435657) (leaf 437334549187))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121509793800269) (.fork (leaf 68727597867061) (leaf 141303956250817))) (.fork (.fork (leaf 76425118900227) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 4260169)))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 4538777)) (.fork (leaf 124801482776611) (leaf 132505178595533))) (.fork (.fork (leaf 100617059360903) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 96218744217647))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332287348809) (.fork (leaf 140204578824383) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 132506789388457) (leaf 655)) (.fork (leaf 112711552868493) (leaf 4211023)))) (.fork (.fork (.fork (leaf 473577759523) (leaf 99517816021045)) (.fork (leaf 583) (leaf 101716972740661))) (.fork (.fork (leaf 83022322917507) (leaf 1223161534422098876556561989742)) (.fork (leaf 88521223397517) (leaf 56908557))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 48856629288) (leaf 46734143692805))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 4497955)) (.fork (leaf 4424105) (leaf 58384761)))) (.fork (.fork (.fork (leaf 4555177) (leaf 140204713140347)) (.fork (leaf 4243835) (leaf 4555201))) (.fork (.fork (leaf 55530505150469) (leaf 4473315)) (.fork (leaf 4506001) (leaf 101716973494325))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 593) (leaf 138003407855771)) (.fork (leaf 91818818592899) (leaf 4432411))) (.fork (.fork (leaf 16079778123998781467) (leaf 136905372803273)) (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248)))) (.fork (.fork (.fork (leaf 665) (leaf 4555253)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 635))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 57449295) (leaf 106114751783085))) (.fork (.fork (leaf 1267728283084202655529647472768) (leaf 1129071441495703231432567619656)) (.fork (leaf 69826572574767) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 86322065793051) (leaf 56531679)) (.fork (leaf 4309265) (leaf 1104319288879598739917588643902))) (.fork (.fork (leaf 72019286728707) (leaf 138004481663099)) (.fork (leaf 940910596906454227163330347068) (leaf 55401045))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 4522421) (leaf 615))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 139103053652125)) (.fork (leaf 114912724033613) (leaf 4309361)))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 139100905971885) (leaf 124801482793059)) (.fork (leaf 5014110) (leaf 54303183))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 99517413531813))) (.fork (.fork (leaf 58186665) (leaf 141304358985975)) (.fork (leaf 4325759) (leaf 62129453998121)))) (.fork (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 4456887) (leaf 645))) (.fork (.fork (leaf 4506061) (leaf 827006209981051255601953816590)) (.fork (leaf 138005018599603) (leaf 57645927))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 4407731)) (.fork (leaf 68725718556749) (leaf 569))) (.fork (.fork (leaf 99509627953173) (leaf 52229017165851)) (.fork (leaf 4587977) (leaf 132507192058031)))) (.fork (.fork (.fork (leaf 464718308107) (leaf 46732801122309)) (.fork (leaf 129208120270947) (leaf 54876693))) (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 48934106603603) (leaf 58384717))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489643) (.fork (leaf 140204578857083) (leaf 4440531))) (.fork (.fork (leaf 124808194449539) (leaf 134705812644067)) (.fork (leaf 98416693764227) (leaf 4342025)))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 40669405231)) (.fork (leaf 965653078595662189055595044870) (leaf 121509793849421))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 4522397)) (.fork (leaf 57088803) (leaf 66526426865737))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 1208304440598833875861399470184) (leaf 56171187))) (.fork (.fork (leaf 4260193) (leaf 45501833335)) (.fork (leaf 87420906365063) (leaf 443509318355)))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361)) (.fork (leaf 58006419) (leaf 4555181))) (.fork (.fork (leaf 4587989) (leaf 43432789811215)) (.fork (leaf 1084509830362490931464203714614) (leaf 53332690018385))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 639) (.fork (leaf 4530727) (leaf 106114751766673))) (.fork (.fork (leaf 53332555767885) (leaf 4456961)) (.fork (leaf 16480616639220310139) (leaf 120407194820635)))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 4407743)) (.fork (leaf 46843117578) (leaf 448073278175))) (.fork (.fork (leaf 114912724066449) (leaf 58384685)) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4358525) (leaf 121510330736837)) (.fork (leaf 51944013910) (leaf 131407277777123))) (.fork (.fork (leaf 87421443301511) (leaf 454248047345)) (.fork (leaf 629) (leaf 110512261111943)))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892)) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (.fork (leaf 461765157637) (leaf 140200686117039)) (.fork (leaf 124802288115811) (leaf 114912858317001))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 58383297) (leaf 105015105904687))) (.fork (.fork (leaf 66526426882133) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313)))) (.fork (.fork (.fork (leaf 653) (leaf 111610833232003)) (.fork (leaf 53942691) (leaf 134705544077493))) (.fork (.fork (leaf 653673446877058986333161201670) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 52231030431771))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56892171) (.fork (leaf 42336097181701) (leaf 129207851311203))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 55056939)) (.fork (leaf 137996964552795) (leaf 4391251)))) (.fork (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4596271) (leaf 61029942616163))))) :=
  ⟨⟨⟨(monoC true 23 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555235) (.fork (leaf 4571537) (leaf 452368769771))) (.fork (.fork (leaf 4260105) (leaf 599)) (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336)))) (.fork (.fork (.fork (leaf 4424093) (leaf 53332287332425)) (.fork (leaf 4210991) (leaf 85218258313243))) (.fork (.fork (leaf 132506789159081) (leaf 119309428007063)) (.fork (leaf 56138415) (leaf 136901614280857))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (.fork (leaf 671) (leaf 1143928535577245169356555534414))) (.fork (.fork (leaf 473980461859) (leaf 4440493)) (.fork (leaf 57731273269289) (leaf 455590388467)))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 5218380)) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 67626341195803) (leaf 69826438291503))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16476099295160590435) (.fork (leaf 44535523156043) (leaf 139104127393965))) (.fork (.fork (leaf 463241732871) (leaf 125909315919971)) (.fork (leaf 54680061) (leaf 132505178595473)))) (.fork (.fork (.fork (leaf 4301323) (leaf 97318390243373)) (.fork (leaf 4407803) (leaf 4268551))) (.fork (.fork (leaf 56630151028807) (leaf 4506085)) (.fork (leaf 55433817) (leaf 110510650499207))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 435857973953) (.fork (leaf 121510062301261) (leaf 4391281))) (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 851768033450220264447797690392) (leaf 141304224751809)))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 812149115899509319876720771140)) (.fork (leaf 4506089) (leaf 56351433))) (.fork (.fork (leaf 5218911) (leaf 4506063)) (.fork (leaf 62128917192781) (leaf 96218610196615))))) :=
  ⟨⟨⟨(incC true 3 7 2 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 476799378221) (.fork (leaf 96218744414255) (leaf 141304358985919))) (.fork (.fork (leaf 136904835915977) (leaf 55827081)) (.fork (leaf 4555191) (leaf 43488321625)))) (.fork (.fork (.fork (leaf 69826975162423) (leaf 136905641074869)) (.fork (leaf 472369652513) (leaf 4522419))) (.fork (.fork (leaf 38655893521) (leaf 99513654550581)) (.fork (leaf 1168690358751333830316596461656) (leaf 114912858317003))))) :=
  ⟨⟨⟨(incC true 30 61 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 54431396159491)) (.fork (leaf 990414902064898750246649135120) (leaf 55024167))) (.fork (.fork (leaf 4571563) (leaf 140204578398331)) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261)))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 69825498701855)) (.fork (leaf 139103053717709) (leaf 53002939))) (.fork (.fork (leaf 121510062301381) (leaf 4227441)) (.fork (leaf 467805692693) (leaf 66526963769417))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358969537) (.fork (leaf 26941189365777) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 681)))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 475322802985)) (.fork (leaf 4235779) (leaf 55777923))) (.fork (.fork (leaf 43085619283) (leaf 66524279119913)) (.fork (leaf 53746059) (leaf 54428711542787))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 106113677893785) (leaf 40133315338245))) (.fork (.fork (leaf 68725987057741) (leaf 4555265)) (.fork (leaf 136903761928345) (leaf 4473289)))) (.fork (.fork (.fork (leaf 56711925) (leaf 47245819920)) (.fork (leaf 133606032564323) (leaf 132505178579089))) (.fork (.fork (leaf 137997098901611) (leaf 58384695)) (.fork (leaf 103915459813421) (leaf 141304224768245))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 4440517) (leaf 66528037642343))) (.fork (.fork (leaf 100615582834823) (leaf 42414448713)) (.fork (leaf 130305886822477) (leaf 66528306044981)))) (.fork (.fork (.fork (leaf 4243789) (leaf 80823165411331)) (.fork (leaf 62129856897103) (leaf 16512158879041675419))) (.fork (.fork (leaf 138004481728683) (leaf 4571545)) (.fork (leaf 56498907) (leaf 4227345))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 140200551833775) (leaf 124802288148579)) (.fork (leaf 133) (leaf 54483429))) (.fork (.fork (leaf 114912858316945) (leaf 62128917192721)) (.fork (leaf 478410187567) (leaf 37933755179011)))) (.fork (.fork (.fork (leaf 131403384971311) (leaf 66526963769431)) (.fork (leaf 140204578693311) (leaf 136904835899593))) (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 871577492225609515379708264480) (leaf 112711552966797))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440565) (.fork (leaf 57826173) (leaf 134702322065461))) (.fork (.fork (leaf 91818415939715) (leaf 121506840682651)) (.fork (leaf 466194883345) (leaf 4456897)))) (.fork (.fork (.fork (leaf 4243813) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 139105066262651))) (.fork (.fork (leaf 4522489) (leaf 4456873)) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 470624609051) (.fork (leaf 97318524526737) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 102814874558491)))) (.fork (.fork (.fork (leaf 463107498759) (leaf 4260217)) (.fork (leaf 58384657) (leaf 72020360470531))) (.fork (.fork (leaf 138004481400955) (leaf 1119166712108022117865006071876)) (.fork (leaf 4440549) (leaf 55417431))))) :=
  ⟨⟨⟨(incC true 26 52 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 21 42 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555189) (.fork (leaf 41743278143) (leaf 84122371432583))) (.fork (.fork (leaf 53188935) (leaf 4334095)) (.fork (leaf 57252663) (leaf 141304224751857)))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 4587991)) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 141304358985967))) (.fork (.fork (leaf 54628696190) (leaf 132506789404873)) (.fork (leaf 55810695) (leaf 4473271)))) (.fork (.fork (.fork (leaf 43354087511) (leaf 1183547452611514839356069363806)) (.fork (leaf 29140078338053) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 472235418401) (leaf 4440499)) (.fork (leaf 38521659407) (leaf 99513654517813))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 140203907735759) (leaf 133606166782051))) (.fork (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)) (.fork (leaf 58384719) (leaf 4506027)))) (.fork (.fork (.fork (leaf 4243797) (leaf 140204578791547)) (.fork (leaf 124808731320451) (leaf 65428391780451))) (.fork (.fork (leaf 50467438656) (leaf 128108474425541)) (.fork (leaf 116008879808643) (leaf 452637237995))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 38 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4374793) (.fork (leaf 134702322327605) (leaf 69825498701903))) (.fork (.fork (leaf 4972590) (leaf 4407687)) (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (leaf 4538781) (leaf 467671458581)) (.fork (leaf 131404458745903) (leaf 141304358969585))) (.fork (.fork (leaf 26941189365801) (leaf 119311039013063)) (.fork (leaf 62129722662957) (leaf 48933703852041))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 460154348287) (leaf 138001528610971))) (.fork (.fork (leaf 4292961) (leaf 679)) (.fork (leaf 34638307647519) (leaf 96216999387271)))) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 4571565)) (.fork (leaf 4465183) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 118210990497927) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 43433863553039))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)) (by decide +kernel)),⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 119310501748873))) (.fork (.fork (leaf 4555249) (leaf 132504104607917)) (.fork (leaf 16476112489837125755) (leaf 4456895)))) (.fork (.fork (.fork (leaf 127008962797667) (leaf 137997233135739)) (.fork (leaf 58384687) (leaf 95118829920301))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 4391293)) (.fork (leaf 42280214599) (leaf 92919001391241))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 22 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332555735117) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (.fork (leaf 140200686117023) (leaf 124801482776643)) (.fork (leaf 53331750363153) (leaf 127004935774343)))) (.fork (.fork (.fork (leaf 478275953455) (leaf 140204578824415)) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 4473305))) (.fork (.fork (leaf 78624276406403) (leaf 708149458509379421723259224078)) (.fork (leaf 4506059) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451)) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 4407723))))) :=
  ⟨⟨⟨(monoC true 28 8 (by decide)),⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (.fork (leaf 139105067032699) (leaf 119311441764563))) (.fork (.fork (leaf 4358523) (leaf 124807791796355)) (.fork (leaf 65427989127267) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 4588003) (leaf 4276489)) (.fork (leaf 40266702889) (leaf 109411541508227))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 4440477)) (.fork (leaf 57072417) (leaf 66526963769429))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 88520954912905)) (.fork (leaf 56154801) (leaf 45099130993))) (.fork (.fork (leaf 443375084243) (leaf 1143928535577249675704961974350)) (.fork (leaf 62127843434573) (leaf 57990033)))) (.fork (.fork (.fork (leaf 4489645) (leaf 4522453)) (.fork (leaf 53286355050) (leaf 118209782145159))) (.fork (.fork (leaf 55630449) (leaf 1084509830141125496230477217846)) (.fork (leaf 66524279136309) (leaf 1138976170440675999679115264076))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489713) (.fork (leaf 97318390276241) (leaf 67626072694811))) (.fork (.fork (leaf 1267728283084220674327277469824) (leaf 119311307448473)) (.fork (leaf 61029808201775) (leaf 4211019)))) (.fork (.fork (.fork (leaf 127008827564131) (leaf 447939044063)) (.fork (leaf 4325753) (leaf 58384671))) (.fork (.fork (leaf 4440571) (leaf 114912724066501)) (.fork (leaf 4555237) (leaf 454113813233))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 92919001325703) (leaf 130306155323469))) (.fork (.fork (leaf 67627817787491) (leaf 128107668906181)) (.fork (leaf 4424089) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 445120127705)) (.fork (leaf 31338833174537) (leaf 53331750395921))) (.fork (.fork (leaf 58219437) (leaf 53332287348821)) (.fork (leaf 457335431929) (leaf 4571575))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 649) (.fork (leaf 4374841) (leaf 139104664461493))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 34636696870927) (leaf 4407755)))) (.fork (.fork (.fork (leaf 56875785) (leaf 46734412161093)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1049843277800703140339202981928) (leaf 58384737))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4342101) (leaf 138005018534011)) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (.fork (leaf 65427854876743) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 121510330736797)))) (.fork (.fork (.fork (leaf 4260209) (leaf 1064700371882249584611597336622)) (.fork (leaf 62125695688749) (leaf 86322064891931))) (.fork (.fork (leaf 128107668906183) (leaf 1010224360840251973481320742936)) (.fork (leaf 106115557138605) (leaf 4366867))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69823216607263) (.fork (leaf 53331750412305) (leaf 124806046703747))) (.fork (.fork (leaf 58039191) (leaf 118211393151111)) (.fork (leaf 119311441272983) (leaf 643)))) (.fork (.fork (.fork (leaf 53762445) (leaf 4440525)) (.fork (leaf 69827109511223) (leaf 138005287166179))) (.fork (.fork (leaf 57629541) (leaf 99509896421429)) (.fork (leaf 4465183) (leaf 18144022454287))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 6 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506057) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 141304224768237)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913))) (.fork (.fork (leaf 118207768879239) (leaf 633)) (.fork (leaf 110512261243017) (leaf 437468783299))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112713163448397) (.fork (leaf 66528305913909) (leaf 57432909))) (.fork (.fork (leaf 4276569) (leaf 99517815234611)) (.fork (leaf 119311441666201) (leaf 89619258433539)))) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)) (.fork (leaf 4309321) (leaf 132507057823917))) (.fork (.fork (leaf 87421711769627) (leaf 56515293)) (.fork (leaf 4260113) (leaf 54499815))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 127005338427527) (leaf 7129)) (.fork (leaf 136904835899561) (leaf 106115288703129))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 473711993635)) (.fork (leaf 56924943) (leaf 4489665)))) (.fork (.fork (.fork (leaf 49259331630) (leaf 4407779)) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel)),(limitC h true)⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4522433)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4489617) (leaf 101716973625397)) (.fork (leaf 39729766433) (leaf 138003676356763))) (.fork (.fork (leaf 83022725570691) (leaf 1223161534459014884902751813742)) (.fork (leaf 466329117457) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 85214231748627) (.fork (leaf 16084282273381965851) (leaf 128108474212521))) (.fork (.fork (leaf 119307817394327) (leaf 56007327)) (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712)))) (.fork (.fork (.fork (leaf 44562194537) (leaf 68723570810925)) (.fork (leaf 56628540203047) (leaf 57842559))) (.fork (.fork (leaf 130303738880045) (leaf 141304224768221)) (.fork (leaf 62129454243881) (leaf 52615184480)))))) (.fork (.fork (.fork (.fork (leaf 42548682827) (.fork (leaf 130306960629837) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 97318524526761) (leaf 1267728283010415679234809266304)) (.fork (leaf 136903762043033) (leaf 107211444477955)))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 69826572574799)) (.fork (leaf 139104396091565) (leaf 86322065858587))) (.fork (.fork (leaf 54516201) (leaf 132505178595529)) (.fork (leaf 931005867666333557036501762136) (leaf 72018749857795))))) (.fork (.fork (.fork (leaf 95119232770093) (.fork (leaf 138005018271867) (leaf 125908377247941))) (.fork (.fork (leaf 65427854876711) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 4473269)))) (.fork (.fork (.fork (leaf 52232641437727) (leaf 41206341687)) (.fork (leaf 4292977) (leaf 112706183602189))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 141304358904001)) (.fork (leaf 87421576536091) (leaf 59930162339885))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956250857) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661))) (.fork (.fork (leaf 103915996946589) (leaf 113811198713999)) (.fork (leaf 62127843434513) (leaf 140204310192311)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (.fork (leaf 43433863667727) (leaf 4407735)) (.fork (leaf 43219853397) (leaf 772530199529286403885239697432))))) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 827006209981051255051862458382) (leaf 138005018599635))) (.fork (.fork (leaf 106113677893777) (leaf 1074605100974805312646807699506)) (.fork (leaf 38118957065) (leaf 34636831121435)))) (.fork (.fork (.fork (leaf 4538825) (leaf 120409073868827)) (.fork (leaf 56728311) (leaf 4399639))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 58384713)))))) (.fork (.fork (.fork (.fork (leaf 4440491) (.fork (leaf 53332555800661) (leaf 139105066770555))) (.fork (.fork (leaf 4407763) (leaf 4391291)) (.fork (leaf 452503003883) (leaf 99516876496949)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 601)) (.fork (leaf 109412615250051) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4489629) (leaf 467537224469)) (.fork (leaf 67627146567755) (leaf 1208304440598833874761887842408))))) (.fork (.fork (.fork (.fork (leaf 460020114175) (leaf 673)) (.fork (leaf 44535523155985) (leaf 140204444672183))) (.fork (.fork (leaf 4506029) (leaf 113812943986823)) (.fork (leaf 455724622579) (leaf 25840603766799)))) (.fork (.fork (.fork (leaf 42817151055) (leaf 4506097)) (.fork (leaf 106113677910161) (leaf 470893077275))) (.fork (.fork (leaf 132503030833321) (leaf 67626072629275)) (.fork (leaf 99509627953203) (leaf 136903762026649)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 107213323526147) (.fork (leaf 102815008776219) (leaf 141304358510783))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 132505178579145) (leaf 4489723)))) (.fork (.fork (.fork (leaf 4374829) (leaf 1158785629363652716748094996564)) (.fork (leaf 4325757) (leaf 119311307448517))) (.fork (.fork (leaf 51809779796) (leaf 56630687899719)) (.fork (leaf 4588005) (leaf 42145980485))))) (.fork (.fork (.fork (leaf 110511187370119) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 141304224686273) (leaf 62125695672337)) (.fork (leaf 119311441764505) (leaf 4456857)))) (.fork (.fork (.fork (leaf 56367819) (leaf 106115691307167)) (.fork (leaf 124801751244899) (leaf 62127843418129))) (.fork (.fork (leaf 100616656707719) (leaf 476933612333)) (.fork (leaf 118211661586583) (leaf 128108608430249)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 43756789853) (leaf 4407775))) (.fork (.fork (leaf 94018647187587) (leaf 53926305)) (.fork (leaf 139104664330421) (leaf 52228882915343)))) (.fork (.fork (.fork (leaf 4440523) (leaf 140203773452463)) (.fork (leaf 48453926946) (leaf 55530505183301))) (.fork (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)) (.fork (leaf 450892194535) (leaf 4374827))))) (.fork (.fork (.fork (leaf 4342099) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741))) (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 1153833264669805403740172337234) (leaf 49796268086)))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4506083)) (.fork (leaf 4538769) (leaf 4227337))) (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 109411004637315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183635021) (.fork (leaf 4407791) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 136905372803241)) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800)))) (.fork (.fork (.fork (leaf 44964896879) (leaf 44535523156041)) (.fork (leaf 4440533) (leaf 66527500754985))) (.fork (.fork (leaf 42682916941) (leaf 31339772813353)) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860))))) (.fork (.fork (.fork (leaf 88521357598865) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (.fork (leaf 67626206978075) (leaf 1129066605497276867736515969096)) (.fork (leaf 16480603444543774819) (leaf 817101480593356629586108497930)))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 120407060602907)) (.fork (leaf 56548065) (leaf 4374801))) (.fork (.fork (leaf 1104319288916514748262704726078) (leaf 54663675)) (.fork (leaf 4276601) (leaf 72022507954179)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 4292909) (leaf 4243837))) (.fork (.fork (leaf 51407077454) (leaf 453979579121)) (.fork (leaf 42334217707533) (leaf 4571573)))) (.fork (.fork (.fork (leaf 623) (leaf 92918464454791)) (.fork (leaf 4358513) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 62125695672361) (leaf 4473321)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 113811198697607) (leaf 444985893593))) (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 141304358985951) (leaf 457201197817)))) (.fork (.fork (.fork (leaf 4522423) (leaf 647)) (.fork (leaf 55528894341157) (leaf 69826975162455))) (.fork (.fork (leaf 136905641205941) (leaf 106113677861009)) (.fork (leaf 57662313) (leaf 4473267))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (.fork (leaf 99509896388629) (leaf 4530727))) (.fork (.fork (leaf 140203907735727) (leaf 464852542219)) (.fork (leaf 99515801968661) (leaf 54430859288579)))) (.fork (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4292907)) (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 58384725) (leaf 140204578660475)) (.fork (leaf 4522451) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 50601672770) (leaf 99516339658901))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415)) (.fork (leaf 4972718) (leaf 911196409186092210184164016208)))) (.fork (.fork (.fork (leaf 4571549) (leaf 57105189)) (.fork (leaf 4407767) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 1208302022488926717672722595944)) (.fork (leaf 56187573) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 4325729) (.fork (leaf 45636067449) (leaf 69823216672815))) (.fork (.fork (leaf 113809185431687) (leaf 58022805)) (.fork (leaf 4235779) (leaf 4211071)))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 53823291506)) (.fork (leaf 641) (leaf 128106594902153))) (.fork (.fork (leaf 69827109511271) (leaf 4588017)) (.fork (leaf 88521223381137) (leaf 57613155))))) (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 132503030833297) (leaf 4432411))) (.fork (.fork (leaf 4456905) (leaf 464449839883)) (.fork (leaf 4522431) (leaf 129207986053219)))) (.fork (.fork (.fork (leaf 137997098901619) (leaf 130303739076653)) (.fork (leaf 4588027) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 52212482138) (leaf 631)) (.fork (leaf 110511187435657) (leaf 437334549187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121509793800269) (.fork (leaf 68727597867061) (leaf 141303956250817))) (.fork (.fork (leaf 76425118900227) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 4260169)))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 4538777)) (.fork (leaf 124801482776611) (leaf 132505178595533))) (.fork (.fork (leaf 100617059360903) (leaf 58399683)) (.fork (leaf 11545476112387) (leaf 96218744217647))))) (.fork (.fork (.fork (leaf 53332287348809) (.fork (leaf 140204578824383) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 132506789388457) (leaf 655)) (.fork (leaf 112711552868493) (leaf 4211023)))) (.fork (.fork (.fork (leaf 473577759523) (leaf 99517816021045)) (.fork (leaf 583) (leaf 101716972740661))) (.fork (.fork (leaf 83022322917507) (leaf 1223161534422098876556561989742)) (.fork (leaf 88521223397517) (leaf 56908557)))))) (.fork (.fork (.fork (.fork (leaf 4424129) (.fork (leaf 48856629288) (leaf 46734143692805))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 4497955)) (.fork (leaf 4424105) (leaf 58384761)))) (.fork (.fork (.fork (leaf 4555177) (leaf 140204713140347)) (.fork (leaf 4243835) (leaf 4555201))) (.fork (.fork (leaf 55530505150469) (leaf 4473315)) (.fork (leaf 4506001) (leaf 101716973494325))))) (.fork (.fork (.fork (.fork (leaf 593) (leaf 138003407855771)) (.fork (leaf 91818818592899) (leaf 4432411))) (.fork (.fork (leaf 16079778123998781467) (leaf 136905372803273)) (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248)))) (.fork (.fork (.fork (leaf 665) (leaf 4555253)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 635)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 57449295) (leaf 106114751783085))) (.fork (.fork (leaf 1267728283084202655529647472768) (leaf 1129071441495703231432567619656)) (.fork (leaf 69826572574767) (leaf 132507057627309)))) (.fork (.fork (.fork (leaf 86322065793051) (leaf 56531679)) (.fork (leaf 4309265) (leaf 1104319288879598739917588643902))) (.fork (.fork (leaf 72019286728707) (leaf 138004481663099)) (.fork (leaf 940910596906454227163330347068) (leaf 55401045))))) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 4522421) (leaf 615))) (.fork (.fork (leaf 767577834835439090877182820374) (leaf 139103053652125)) (.fork (leaf 114912724033613) (leaf 4309361)))) (.fork (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 1010224360840251973481320841240))) (.fork (.fork (leaf 139100905971885) (leaf 124801482793059)) (.fork (leaf 5014110) (leaf 54303183)))))) (.fork (.fork (.fork (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 99517413531813))) (.fork (.fork (leaf 58186665) (leaf 141304358985975)) (.fork (leaf 4325759) (leaf 62129453998121)))) (.fork (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 4456887) (leaf 645))) (.fork (.fork (leaf 4506061) (leaf 827006209981051255601953816590)) (.fork (leaf 138005018599603) (leaf 57645927))))) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 4407731)) (.fork (leaf 68725718556749) (leaf 569))) (.fork (.fork (leaf 99509627953173) (leaf 52229017165851)) (.fork (leaf 4587977) (leaf 132507192058031)))) (.fork (.fork (.fork (leaf 464718308107) (leaf 46732801122309)) (.fork (leaf 129208120270947) (leaf 54876693))) (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 48934106603603) (leaf 58384717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489643) (.fork (leaf 140204578857083) (leaf 4440531))) (.fork (.fork (leaf 124808194449539) (leaf 134705812644067)) (.fork (leaf 98416693764227) (leaf 4342025)))) (.fork (.fork (.fork (leaf 53332690001951) (leaf 40669405231)) (.fork (leaf 965653078595662189055595044870) (leaf 121509793849421))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 4522397)) (.fork (leaf 57088803) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 1208304440598833875861399470184) (leaf 56171187))) (.fork (.fork (leaf 4260193) (leaf 45501833335)) (.fork (leaf 87420906365063) (leaf 443509318355)))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361)) (.fork (leaf 58006419) (leaf 4555181))) (.fork (.fork (leaf 4587989) (leaf 43432789811215)) (.fork (leaf 1084509830362490931464203714614) (leaf 53332690018385)))))) (.fork (.fork (.fork (.fork (leaf 639) (.fork (leaf 4530727) (leaf 106114751766673))) (.fork (.fork (leaf 53332555767885) (leaf 4456961)) (.fork (leaf 16480616639220310139) (leaf 120407194820635)))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 4407743)) (.fork (leaf 46843117578) (leaf 448073278175))) (.fork (.fork (leaf 114912724066449) (leaf 58384685)) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412))))) (.fork (.fork (.fork (.fork (leaf 4358525) (leaf 121510330736837)) (.fork (leaf 51944013910) (leaf 131407277777123))) (.fork (.fork (leaf 87421443301511) (leaf 454248047345)) (.fork (leaf 629) (leaf 110512261111943)))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892)) (.fork (leaf 138004616012003) (leaf 4473241))) (.fork (.fork (leaf 461765157637) (leaf 140200686117039)) (.fork (leaf 124802288115811) (leaf 114912858317001)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 58383297) (leaf 105015105904687))) (.fork (.fork (leaf 66526426882133) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313)))) (.fork (.fork (.fork (leaf 653) (leaf 111610833232003)) (.fork (leaf 53942691) (leaf 134705544077493))) (.fork (.fork (leaf 653673446877058986333161201670) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 56892171) (.fork (leaf 42336097181701) (leaf 129207851311203))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 55056939)) (.fork (leaf 137996964552795) (leaf 4391251)))) (.fork (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4596271) (leaf 61029942616163)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (.fork (leaf 4571537) (leaf 452368769771))) (.fork (.fork (leaf 4260105) (leaf 599)) (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336)))) (.fork (.fork (.fork (leaf 4424093) (leaf 53332287332425)) (.fork (leaf 4210991) (leaf 85218258313243))) (.fork (.fork (leaf 132506789159081) (leaf 119309428007063)) (.fork (leaf 56138415) (leaf 136901614280857))))) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (.fork (leaf 671) (leaf 1143928535577245169356555534414))) (.fork (.fork (leaf 473980461859) (leaf 4440493)) (.fork (leaf 57731273269289) (leaf 455590388467)))) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (leaf 5218380)) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 470758843163) (leaf 106114751766697)) (.fork (leaf 67626341195803) (leaf 69826438291503))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16476099295160590435) (.fork (leaf 44535523156043) (leaf 139104127393965))) (.fork (.fork (leaf 463241732871) (leaf 125909315919971)) (.fork (leaf 54680061) (leaf 132505178595473)))) (.fork (.fork (.fork (leaf 4301323) (leaf 97318390243373)) (.fork (leaf 4407803) (leaf 4268551))) (.fork (.fork (leaf 56630151028807) (leaf 4506085)) (.fork (leaf 55433817) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 435857973953) (.fork (leaf 121510062301261) (leaf 4391281))) (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 851768033450220264447797690392) (leaf 141304224751809)))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 812149115899509319876720771140)) (.fork (leaf 4506089) (leaf 56351433))) (.fork (.fork (leaf 5218911) (leaf 4506063)) (.fork (leaf 62128917192781) (leaf 96218610196615)))))) (.fork (.fork (.fork (.fork (leaf 476799378221) (.fork (leaf 96218744414255) (leaf 141304358985919))) (.fork (.fork (leaf 136904835915977) (leaf 55827081)) (.fork (leaf 4555191) (leaf 43488321625)))) (.fork (.fork (.fork (leaf 69826975162423) (leaf 136905641074869)) (.fork (leaf 472369652513) (leaf 4522419))) (.fork (.fork (leaf 38655893521) (leaf 99513654550581)) (.fork (leaf 1168690358751333830316596461656) (leaf 114912858317003))))) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 54431396159491)) (.fork (leaf 990414902064898750246649135120) (leaf 55024167))) (.fork (.fork (leaf 4571563) (leaf 140204578398331)) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261)))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 69825498701855)) (.fork (leaf 139103053717709) (leaf 53002939))) (.fork (.fork (leaf 121510062301381) (leaf 4227441)) (.fork (leaf 467805692693) (leaf 66526963769417)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358969537) (.fork (leaf 26941189365777) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 681)))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 475322802985)) (.fork (leaf 4235779) (leaf 55777923))) (.fork (.fork (leaf 43085619283) (leaf 66524279119913)) (.fork (leaf 53746059) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 106113677893785) (leaf 40133315338245))) (.fork (.fork (leaf 68725987057741) (leaf 4555265)) (.fork (leaf 136903761928345) (leaf 4473289)))) (.fork (.fork (.fork (leaf 56711925) (leaf 47245819920)) (.fork (leaf 133606032564323) (leaf 132505178579089))) (.fork (.fork (leaf 137997098901611) (leaf 58384695)) (.fork (leaf 103915459813421) (leaf 141304224768245)))))) (.fork (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 4440517) (leaf 66528037642343))) (.fork (.fork (leaf 100615582834823) (leaf 42414448713)) (.fork (leaf 130305886822477) (leaf 66528306044981)))) (.fork (.fork (.fork (leaf 4243789) (leaf 80823165411331)) (.fork (leaf 62129856897103) (leaf 16512158879041675419))) (.fork (.fork (leaf 138004481728683) (leaf 4571545)) (.fork (leaf 56498907) (leaf 4227345))))) (.fork (.fork (.fork (.fork (leaf 140200551833775) (leaf 124802288148579)) (.fork (leaf 133) (leaf 54483429))) (.fork (.fork (leaf 114912858316945) (leaf 62128917192721)) (.fork (leaf 478410187567) (leaf 37933755179011)))) (.fork (.fork (.fork (leaf 131403384971311) (leaf 66526963769431)) (.fork (leaf 140204578693311) (leaf 136904835899593))) (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 871577492225609515379708264480) (leaf 112711552966797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (.fork (leaf 57826173) (leaf 134702322065461))) (.fork (.fork (leaf 91818415939715) (leaf 121506840682651)) (.fork (leaf 466194883345) (leaf 4456897)))) (.fork (.fork (.fork (leaf 4243813) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 139105066262651))) (.fork (.fork (leaf 4522489) (leaf 4456873)) (.fork (leaf 58384765) (leaf 1138976170883411369896294056012))))) (.fork (.fork (.fork (leaf 470624609051) (.fork (leaf 97318524526737) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 102814874558491)))) (.fork (.fork (.fork (leaf 463107498759) (leaf 4260217)) (.fork (leaf 58384657) (leaf 72020360470531))) (.fork (.fork (leaf 138004481400955) (leaf 1119166712108022117865006071876)) (.fork (leaf 4440549) (leaf 55417431)))))) (.fork (.fork (.fork (.fork (leaf 4555189) (.fork (leaf 41743278143) (leaf 84122371432583))) (.fork (.fork (leaf 53188935) (leaf 4334095)) (.fork (leaf 57252663) (leaf 141304224751857)))) (.fork (.fork (.fork (leaf 26941055115281) (leaf 4587991)) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569))))) (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 141304358985967))) (.fork (.fork (leaf 54628696190) (leaf 132506789404873)) (.fork (leaf 55810695) (leaf 4473271)))) (.fork (.fork (.fork (leaf 43354087511) (leaf 1183547452611514839356069363806)) (.fork (leaf 29140078338053) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 472235418401) (leaf 4440499)) (.fork (leaf 38521659407) (leaf 99513654517813))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 140203907735759) (leaf 133606166782051))) (.fork (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)) (.fork (leaf 58384719) (leaf 4506027)))) (.fork (.fork (.fork (leaf 4243797) (leaf 140204578791547)) (.fork (leaf 124808731320451) (leaf 65428391780451))) (.fork (.fork (leaf 50467438656) (leaf 128108474425541)) (.fork (leaf 116008879808643) (leaf 452637237995))))) (.fork (.fork (.fork (leaf 4374793) (.fork (leaf 134702322327605) (leaf 69825498701903))) (.fork (.fork (leaf 4972590) (leaf 4407687)) (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (leaf 4538781) (leaf 467671458581)) (.fork (leaf 131404458745903) (leaf 141304358969585))) (.fork (.fork (leaf 26941189365801) (leaf 119311039013063)) (.fork (leaf 62129722662957) (leaf 48933703852041)))))) (.fork (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (.fork (leaf 460154348287) (leaf 138001528610971))) (.fork (.fork (leaf 4292961) (leaf 679)) (.fork (leaf 34638307647519) (leaf 96216999387271)))) (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 4571565)) (.fork (leaf 4465183) (leaf 945862961526514563876414799934))) (.fork (.fork (leaf 118210990497927) (leaf 53689057392)) (.fork (leaf 455858856691) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 119310501748873))) (.fork (.fork (leaf 4555249) (leaf 132504104607917)) (.fork (leaf 16476112489837125755) (leaf 4456895)))) (.fork (.fork (.fork (leaf 127008962797667) (leaf 137997233135739)) (.fork (leaf 58384687) (leaf 95118829920301))) (.fork (.fork (leaf 1158785629216065251710269030484) (leaf 4391293)) (.fork (leaf 42280214599) (leaf 92919001391241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332555735117) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (.fork (leaf 140200686117023) (leaf 124801482776643)) (.fork (leaf 53331750363153) (leaf 127004935774343)))) (.fork (.fork (.fork (leaf 478275953455) (leaf 140204578824415)) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852))))) (.fork (.fork (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 4473305))) (.fork (.fork (leaf 78624276406403) (leaf 708149458509379421723259224078)) (.fork (leaf 4506059) (leaf 1109252612881106658073752371264)))) (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451)) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507588) (.fork (leaf 139105067032699) (leaf 119311441764563))) (.fork (.fork (leaf 4358523) (leaf 124807791796355)) (.fork (leaf 65427989127267) (leaf 50064736314)))) (.fork (.fork (.fork (leaf 4588003) (leaf 4276489)) (.fork (leaf 40266702889) (leaf 109411541508227))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 4440477)) (.fork (leaf 57072417) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 88520954912905)) (.fork (leaf 56154801) (leaf 45099130993))) (.fork (.fork (leaf 443375084243) (leaf 1143928535577249675704961974350)) (.fork (leaf 62127843434573) (leaf 57990033)))) (.fork (.fork (.fork (leaf 4489645) (leaf 4522453)) (.fork (leaf 53286355050) (leaf 118209782145159))) (.fork (.fork (leaf 55630449) (leaf 1084509830141125496230477217846)) (.fork (leaf 66524279136309) (leaf 1138976170440675999679115264076)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489713) (.fork (leaf 97318390276241) (leaf 67626072694811))) (.fork (.fork (leaf 1267728283084220674327277469824) (leaf 119311307448473)) (.fork (leaf 61029808201775) (leaf 4211019)))) (.fork (.fork (.fork (leaf 127008827564131) (leaf 447939044063)) (.fork (leaf 4325753) (leaf 58384671))) (.fork (.fork (leaf 4440571) (leaf 114912724066501)) (.fork (leaf 4555237) (leaf 454113813233))))) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 92919001325703) (leaf 130306155323469))) (.fork (.fork (leaf 67627817787491) (leaf 128107668906181)) (.fork (leaf 4424089) (leaf 461630923525)))) (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 445120127705)) (.fork (leaf 31338833174537) (leaf 53331750395921))) (.fork (.fork (leaf 58219437) (leaf 53332287348821)) (.fork (leaf 457335431929) (leaf 4571575)))))) (.fork (.fork (.fork (.fork (leaf 649) (.fork (leaf 4374841) (leaf 139104664461493))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 34636696870927) (leaf 4407755)))) (.fork (.fork (.fork (leaf 56875785) (leaf 46734412161093)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 1049843277800703140339202981928) (leaf 58384737))))) (.fork (.fork (.fork (.fork (leaf 4342101) (leaf 138005018534011)) (.fork (leaf 97318389293101) (leaf 125908377215173))) (.fork (.fork (leaf 65427854876743) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 121510330736797)))) (.fork (.fork (.fork (leaf 4260209) (leaf 1064700371882249584611597336622)) (.fork (leaf 62125695688749) (leaf 86322064891931))) (.fork (.fork (leaf 128107668906183) (leaf 1010224360840251973481320742936)) (.fork (leaf 106115557138605) (leaf 4366867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823216607263) (.fork (leaf 53331750412305) (leaf 124806046703747))) (.fork (.fork (leaf 58039191) (leaf 118211393151111)) (.fork (leaf 119311441272983) (leaf 643)))) (.fork (.fork (.fork (leaf 53762445) (leaf 4440525)) (.fork (leaf 69827109511223) (leaf 138005287166179))) (.fork (.fork (leaf 57629541) (leaf 99509896421429)) (.fork (leaf 4465183) (leaf 18144022454287))))) (.fork (.fork (.fork (leaf 4506057) (.fork (leaf 464584073995) (leaf 47380054034))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 141304224768237)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913))) (.fork (.fork (leaf 118207768879239) (leaf 633)) (.fork (leaf 110512261243017) (leaf 437468783299)))))) (.fork (.fork (.fork (.fork (leaf 112713163448397) (.fork (leaf 66528305913909) (leaf 57432909))) (.fork (.fork (leaf 4276569) (leaf 99517815234611)) (.fork (leaf 119311441666201) (leaf 89619258433539)))) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)) (.fork (leaf 4309321) (leaf 132507057823917))) (.fork (.fork (leaf 87421711769627) (leaf 56515293)) (.fork (leaf 4260113) (leaf 54499815))))) (.fork (.fork (.fork (.fork (leaf 127005338427527) (leaf 7129)) (.fork (leaf 136904835899561) (leaf 106115288703129))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 473711993635)) (.fork (leaf 56924943) (leaf 4489665)))) (.fork (.fork (.fork (leaf 49259331630) (leaf 4407779)) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281874,3961659608259595000986059673640,127596536630518583343,8451416384296690532723298357,559878120757257931113495510918467669,147384471648,109803245665,8212023098997335974059544682,4476666848432088471460022194283,36775956588,38386765933,38923702382,40534511727,43219193968,44830003313,45366939762,49125494899,51273240692,52884050037,53420986486,53957922935,54494859384,55568732281,56105668730,56642605179,57179541628,57716478077,58253414526,59327287423,59864223872,62548906113,64159715458,64696651907,66307461252,66844397701,1901354979464,1907260625033,127989809984170758283,15624128417435798,15575371702440087,1038482444534174224814234,303476245283290184458277050,1761687081151,120541450433,122688147651,146312696004,150605435078,148996395207,145238757576,146312433865,147384996042,117857095886,37971087502987729356439623719227602,114098213075,103009051139467647226075,281815159004974887521045105129060307165,244597424051107799771622916636940865759,252573684006177816238196290913606439136,8153984033592630577723019491,4482700129461215894136961126892461297893,281815158975264327168581929053797486822,265865153430275555696232120871325012199,148461097192,150606221547,313717929374222723495298551660548100333,3644632100508856551023087980790,15324652449206525,1797660381440,15320253865824513,37808897559263344393583656522289413,1031704150026294503215369,145237709069,311057201673539447808240220712296157455,150605697296,148997968145,126769088193474859283,133427400981,1846523040022,1852427899160,1834710438169,15223485031092515,206045024979905363008398324755000398116,145239019815,281811021314183953288591506789509632296,121467801659600867627,15421421283807533,148459786547,90882677945258400215863650326554063069792228908060639396839875500151092,123125328636371276085,15131114779873590,126764729727234609465,4721985020816235739213540194724495855935,3268289863133344097525284802880,70581075010332554258768285503813,1051739546661867618931017,147386044754,3693336544184602964,4615343940339763719919879950678,148995608919,123954087878666981724,15025548778312029,148458738029,114098475374,311059716959742275538589418610991174002,122296565148254540148,135573836150,84776730019711454914702035512877163176652828840311,302758885973136479695930529581012920197516988795,127161046494980149629,1051739115552189626388862,8398524109233535368553402751,8345329897430965788102201728,8015285767888661174575796609,126372767029025149314,8371927150906203168004215171,8068479389395420396321345924,8121673306050084797419721093,8148270264377416997968908678,27585295333006009325259093646643591,38682441475266792854423040603865357403099537,1051738754028333201691041,128386126751916298660,8451413137669663191098036647,45110495644783211040979675639321001,90989004122520579011121121537226811674958311461291,1041729071504341245628848,121503834854666342834,126764681347112178099,123918058929422537141,244591987919667144500475095206665294263,121936281575574475192,3367337155829698736964179202489,90989004122520579011160741663113041916900956967354,285804384960600707011213509683399037380,69235813985132034476676201386438,20402606538,1870148243915,41945271053836209382297112546185677,15122317612913102,69235813985132070505473220350416,3268289863133308068728265839057,70581075010332608579074835452373,225985960004830868458990729612585734614,15623750214062553,271179793743935201531046476141237637601,145237971427,120674974606304743909,69235813991036703948119510979050,303082726124846467286565897874597745131,170730656236,4736615763168766612058005986942802563566,4692738435204877347167925724912848835055,303082563865569638664074849975632400881,2245084719930842731892409035180924195726550363647269552961670473362750680527285058544450933247]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 61347400858490478169262456928858044477246982088033299465448582197465307726904703135831612148475791839986190386627832494832797872847131571923410438601696309158641233253091105015192971313113550288068406269543558120104192327112674511460462250535685084307329965395144147709166169493117963462265171469899188372868619308534802939563421448914006357642286130893139543306588984241300275322287495802242570696177357302546490054241763282174841468015985974931111747765816652856304118795424688299728553210754185493851248515157611963367555234154648288120165635514411708209365761475143191382052885636292100414168800917862387663938212189836632045785433354736005474754961448310482520343335529624652276964378247605704919726221493642982712805260608099682605498694821771436315884312685699822134879973380466196210380951065755089836059040100486280102575909909028386332488962044638380839563626716608218845981981838254590297570330293713992352827428217346029645201122985634585499309953836835156211124374676949498508188199066923111473603704937306728997731614827942701187678425086489513863486132425346432901440188155475776802427264427981268330210243505400029430482859711274895787983223542400560750440254341526472500711544596523235634557121135237274275121764368270955713917774901315870418864514686801370326205907843110722262703748401772922943449437802648984892364926861649790833776782555019693565410641669568753319775062974816128207469328447980674323212178927718596875914843857616983543629925666856259095503650166790580149317538180918228643312514608840714735883765209327934650107509064940960183922187270866198184996370412054379901384555878986609823668243003549016406485522173570639085157342561148376133937570161396165861929011250156777389292426436038260166944973944263622642094422406263253525869247040803516147698655317858573979455451091020505978786125907334753612514733776351811703040263522186753810050795003036645991098840466770236643162797146692139849837817229825477992872859511902628925071728343544619299405901403794614832556614525752636499514586879305364329634862366595498732011624425187769375523483855593030431934368299051236131952692818993714851561230722660278264053928771936903191762375785769236122650151150436178306789191563995796479773578401486579143872362474009194114511946692848967760597475910829852332051516672009888351761408287770864010953522953340690162187360993922544116208449939817862731067763122348583679012889360701105791681144767500774664037947637652322677074167730487406873520287614883022405936749499627110970080055808969768484007801994606200364831640934013633094643990005240630172095104777431957083430285927995489576574800654558331011450727305094463928892941589833387460041762966862599717497753153847936430445603938855098310188309191241313514738089697887176479402639758213922880943020531495343936052855455881621123693069633727462660814655287648087919542709027228964231241631239462583195623243151857100892659808768965616041110003596126732664897293160598559291868431230822544320375554202739888038346923187607331467770199113078685991791121326479163757211300872123078067015196018115966192726211729758558363047744871929215998430231843491601079081206998675785025253117826463004862654053436952328343213958536584107573338687894389755000212987896900518624914841370794642516980220886555944353455989882689848881394290981925487150898780320546707932405280964859205843104237834412682102607165408491973139571099354695118997465495029750953412029868681329856739431759218124170239953595967957182030971378634435324297688859318742294470642571646253762552599242457201598401322)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [46935259005056291691348917409258768979621345560441043971487004086464418308,120540926469,69235815202176403069772645077512,69235818830280045900932190638603,147387617815,43893531317140859200334999466349081,2439314832576714665409562650273912344023579,121900248380509000223,9278111914186368618124499584624895065051238950,46710264359,148457951785,1038482426519775446143538,297762730957926503398663511738679300659,142011306551,1038482372476579113144910,1845986103887,271180036934751020713509114522490376791,244597423456874819511891398246761239128,1031694024579704590013019,37808897559263787151593374316859998,11169770107251326285539671835150819650293544175906856366307442528871,8451637450077511537241461355,1312285674574777629875369380464749965480562,8207659807780135383183833690955486638293357178,4575714142308980677426222142075,233962301564917945434110957298710516349,128386078372599272066,283144549279841255679351079270186554018,9833197860365142662722582444608522269206364668666198790827,124314375698778886830,147385455279,120541909680,4338039321449963725856814863025,3961699507091521129016755229364,4337971620718603565688125330101,4833217761362263787724288037558,148459983546,123918058931033346748,303467979844908465599124161,8451637449356935600889205442,38682441475266792854423040459743572257477315,29857420400348812579478538015904452,27585869709377320450984302746440391,249909548939914125583305533325630411464,37970849813664483375029323816407754,37971156855437289494456716139041483,34400759437766595860423767918645964,244591987919674399236038446894653280973,38782482959815263049639250856088271,3961659608259324778411347677904,2614616411533125878225601499857,4912437462133768681051288769234,4516285764802221305012859179731,3307908780684086572792720855765,3307908780684068547398021354198,2693854246634682870958395888345,3644650234838908665829292249819,3248480404358026903089244672732,3644650234838872628229737812701,3644650234838908665822849798878,3307908780684086572791647113951,4674761435005335321266385851105,288462110706147077643479683010251002594,4516285765982939033117443494627,4516266421989107470946063880932,4516285765982939033116906623717,4516285765982812925730270483174,4654951975344502349295367426791,4635142517454610866992379990760,4635142516864261006841076126441,4991675297235325671585865274090,4635142517454556817199781778156,4338039321449963725853593113325,4338039320564501984921908876014,3406956072347351475513652417263,4833208089955706870690890388208,3961620920271913868842934473458,3961659608259595000986596545267,3961659608259595000986596676340,3961659605898141536976525071093,4833217762395335503445597885174,4575714142308998702819847901943,4575694797429831507103957062392,4575714140242945341170752361209,3367337155829644687171580990202,27585315112239720600590357585597179,29856974738307892383682901658997500,11107018054345552226680508951688139331301643007,27585275498158020602459598824805120,36997383284371293782235699459920641,1834173502211,1881960846084,1894310384389,44461379309302662587322272380752646,44785977091124784314196519618745095,45434994447018386152554990564086536,44786076203709068153779755927016201,45435113311025921607346067968168714,44461557650050641426996599906439947,4736716539004507844794726368940751524620,578212002633638396551788109022761741,42513000181990477314493308056507150,43486734183713736334517103643923215,38803245693227757678421519636638503999542032,2874872264247390952104575085562689161171729,2918428407213271075427887035313955492238098,4736724327786593931330864671223300690707,350936555694264008684753275828303762196,146312172309,146312368918,146312631063,44217990394058842542234905365320473,44218069622222537542325996582736667,44218049870799285927118155486925597,44218168734806821381909232891007775,4331965884616519511943952929877265584930,139865789219,139866051364,2836760639152245844196677129530331121488678,42269789607494636109080268566762280,138791064361,138791981866,138792112939,343625801717446971383782336996761867053,145238233902,145238627119,145238889264,145239282481,145239806770,43893095480028267547037878207058740,43893650181148394655126076870431542,150606680887,45516064608692549449367529447625529,45516143836856244449458620665041723,142551323452,2891205817859595998350817066719414035321662,43081085991640702926038158618202944,144158528321,144158790466,43567685481380364176538565123380036,356912402521302773063167725355582362438,147386569543,147387093832,44542588175880964269109152603312970,44542568424457712653901311507501900,148459918157,148459852622,148460835663,44867027501375695995801217406473041,44867086978116139380684467528078163,148996068180,148998230869,148998493014,45029286778204909359192795416761176,45029366006368604359283886634177369,45029346254945352744076045538366299,140937302876,140939924317,140940972894,142013141855,142014452576,547221897164575450549104420306555745,125539552712201343843,126332283006326477668,69235813992955435547764557419367,304718471400653555709230919671772389061959979881,124314472455802131306,558093268712135992523297119877665644,127989809983096886125,8615846824533484254498001774,123125280256248845168,20317609429279793727313143730333442799907540036141290355,36843219267795729181776880734129774940722039,306680969645231474955778556249171473862293033849,554523564621892117937061686239761275,554523564621893003380777224298435453,306681002312338699365871049618577502850099811199,37202557447264359055945085551459665806037890,308643500556916618612418686195976587650432865156,124710789224084607877,125539504332078912391,4586521565243464228630873813984763253642,125503519518209741707,125539552713275216780,4601143073207005451210001295472451392399,4586521565253371375722615702271308927890,127125013299914675092,127989761602974454677,119053577583770801047,66314175143901789397270967456666,66314182397456707098240155227036,120674974607915553694,4451598676104722037035680516110096110497,4480842665706300445919923415261466694563,3049092192575986951805936803254530428998565,2967424424514961720574726897470906058249128,3010980567480841843898038847222172389315499,3021869603222311874728866834659988972082094,4476666850645913939685159310256,27422946905149826026989548906582963,304413576891686011279253352534727824310,3961699507091521096030601089976,34401264526975211570229864595395514,34401264526975211570229864594412476,281815159004980933183323050757121479614,34401264526975211516177872167637952,34401264523347696187571036261454785,34400789154372610601545474997752771,40080557174451183692190109838808005,36186334530543126292360011998663623,36186334530542978556260243550868425,40080557174451331428278888807470027,26773998937976215624573411356120012,26773998937976510772478590708945869,34401254644007079032566122948039632,220661827365028850651958753277446886354,3005520094411442905564027346306787143685076,2983742022928502843902371371431153978151894,3016409130152912936394855333744603726451672,2940185879962622720579059421679887647085530,2983762629694529639861422054052716298441692,366887292624202845604939561667837629406,348271771372936963457483504523099313120,38803229741518084215638617454737763683701730,2967408469316297797656129390274429104002021,2967429076082324593615180072895991424291816,362234994638955640049776236956856423403,2967429742644047912125308513112351477240814,2836744687442572381413774947629590805648369,359576538647385808303968622836295734260,3054520755248058044302753289776961766134775,356911753345538916631358250414921552890,3010985219048204716938492022647257755358205,368881215955563896099598123408129954815]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 33033476899643993312338735363042735271520250876319687194566326211356372990218502675539341367665059761814955822948531719887640836124389722327752316444362974235829303044388624055476383501101444039365960126338923103387287500322197338932181277824354372498732946045282716622543290975294073449393955723380433277236626978761239992187013937897786381383153651515582074200971267109674188954564354026906180943326304521135744079678402349613690639939633938584232195000419104118384816166167229728818924509919740922184371187480670688547593791621570487807046045133192185619462075659033274583461278445702508979439233617051001624687973713753793015713067914541382956985438057352282801096869468954145474473963741970803078203106109554482809148440151981281931950815976471669496367397613362504173285485676718969692950830156417385974258166346720174755960069181947446792868400293930451157564897739816944965817185063222064160043263299321897415471831013913901074682191017976417380325132077363849911071524320947597714261774728255983277871508479203277044692834532759208489898455551176395734789276923723159542932651054068388941236140184963762856590565972828937636809261776351416084343129773275068187884909766810343133483888891594620416015650982258861533207901369239050003974371953152216462346757850527152722346035014662464648012534195247349417364730178740458993860685669120214981973208821122026309532726963722878728231893120406126110374588941998026174044990770787716275467283370513013287115278092808080856127581423642048087951407697695489199382668121836566070884340428959956788170769657434705249506661817725212921031837875645609838965697375128369273008489225222162728878577214466910081744011019686645045598370042256942796801772232163652844413397546345912520671997964073378803784918715464034005237215726285305835396748714455902990057249014123245965022514455512647224100839775293107157974795712431371052467089669305682145857130103714635985918990310647527273088720780644868070443618411515541317770957140664632000988585238447189459698589241663448048934772577254821368371474122644626286276806203333776177081036411168191935048213981153471336281759421298186798394759313393974697111941486224734718348573123877576072784970054285961561116465204626401078073062659358013657601313352016681949591526500035481355094554802958261409447527013157503485884072888316672194878303404463233897272669766850122160243881187197407091928483661049553240983077204565410868689710740526853430366235149394250034764112515204104223499993446732123284275444242153822599477859035631107297909516637129532056255085243107887329408186382634039285951058420273281024138373554438149254779113757025929587398354682038210848982284798392506125287776239457844428936726525321503678379738410359375742023206780612102443461857902186788245336831219739988300564880405731952298194215276349794756748593964654585376166489744560022891298744642738201383106113589058475047171267059199632892246360966351590641118962013744280337052235132992609413665719187138586438350190585660578884880002738403513563420559343333468834094768873561862541231449906768172190953417969099294361789688556176496845011306456211648311138872268314760619444848579465371230825650242041976584257362977014490196942726220548748621207187003986592704941829067124638172183576641593880123509062312263760687032157728717363745776360424219079884257779462947462289168490217961023200826669726348826196177826657097184374954808854902164763146282297704158665522628195007825722490839348350685808585251912856488935797108652794149713197495025462370130816044239626510504235146619285191808833048502215363562446262071084110284736645317988915344133586301540165490828006234244612017242930952484504794415431593950747516082130311994041526707054373549012527014079467789858090463096499617666479412960362686372220127051612934464795442456872320545618944657696919981281337023372728777173179475622210581227333353473)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3021874921351398066279448450301434391073792,90989004122527890414204376580424069034048866063368,84776730019711454914702050021020106358311085151242,699389860109333570172621569175403847986777805692569076581723280396,32453905642403498421548423659656206,128285350109823019194969492106852176919,34400878286055439148925267734696984,199138920914074981077034114235669564068797784888345,8207632574555172661975951406373918421694551073,8207632574555659469516999989277182159923975203,659893331653958006471979160826178525357322985371863069931754394661,528804409456555926211287964400587814,69909253375505328485190044750889,8533844406189608695457748011,69691375927705657841269740213293,362234264541587750314951799998160933935,271180036964486970131713954655714939952,1051738321682768973370425,4269898485917488187,4601143073207005451210001302069521159233,8615847119681389467405227076,4269898485921682501,29856974733472189069246165476152391,37676168022460406878449888427387776514757704,281816538684202956582497904731472630857,281816538684202956434923952141796217930,1051739150345117590459468,2967408471263488363485682428203099401065553,233962301564954213651421278132505646162,1017796322570415821774348220733730021187127873902842963,34481918767396380456047135513384021,985574056089770304439594369315493324264538,5394935110573593478519119002736637102734289342815338763356,2529137504554099244029602624450007126032148053726306,40242687687381390667784776989447268,559878120758468183801602772959040618,2989207147565264664949718650439538203858030,359576782283967649014792691971842217072,36472992052585668895694808339989382037312625,559878120776602071095822210579633266,3644632099475280368362979759219,162052959838265000531705310262532193951332374688093405877365,8425041082045989695397926006,565394975812547989158280073147683961,3010980567156293577258751758876491555902587,281815159004983351772886099363722728572,8424816769656296485252338813,8478009210553350222332925056,658560318515705160008296009703722559315198462221194370,2945651004599384541626406700688271872791683,29856974723800044138097053927773322,22068053988433535958433386604139659,22068053987224314990913578076607628,244587119903628209580067151134613476494,29856974723799453842295492120581263,1041729107541934894617744,1048517509358860717888657,69909257002875335211928843457683,576495772315336434556851234006439060,38803245693227757678421519348375142498997397,38803245693227757678420338630653635521320087,29856826167367962137818616701555864,29856974723800044138110248872809625,4446978044907077190044716045466,27585225986601521151303505958016157,69909260629505039838295317288096,5476907892474562564267784279201,225978901399467791160198382917081765026,38803245693227757678422257506401452381607075,38803245693227757678422257308210083428471974,22068054025910384210657657361929383,8315993670584956700441744556,570911811031785120832488057880515759,570911811031784087796805531636143283,74910032724984567515422305763830335454836805178548,2571157996416705850811686707949459252914671842661560,233962301564946960096539601573296215225,29856974740725743986883362989511866,297762730888598233683335595109912679611,4736714105253993813023297030399788979388,2009193922800523501053750084256270831228093,23238743155935197955665223674300670464323130559,281815159004980933183323050761953776832,24665990914442893041162545829457291687306368193,111085747517962432178375463102555456231118549840726582411826370,38803229741518044597930287319503132826178755,64551319513739737081937863480516,120309333018770789116161411038318924999,313862054662939795986257278021062068255519806673,362234994718233369408034506071582577876,4480842665567651161519960793686439204053,34400759437766595860423767918613718,4199311454657918706149969073369,8151539913789796376506340571,2967429076082324603288062675563905038324960,3464766213974957800294054792658257875070259762881842868639409657189619,70525617059532784101078759544995407638872422356217,2221506862812869276928591581545175930639615,3021869602897763608088399082635996689437961,4446893415671782936603391169809,32453885830527166342785341260567826,9144400007775491243421273071796042681582359832,8609122225337674333951574607970674652257195290,362231911494812392124038972763471189296,5476927235287676398334579578161,34400957517845468795921689612588341,6106192650954706691718751085419825911500346727732819891514,3971572804703540149990449222980,359574915797112685091926811352596944197,8615833542823565050775147848,8369199392273023774923527498,1631436289504751168270377260731622077106806908810007885,281812644075321763204773898692937880910,128285187791122649653810645145770759503,305741019896759596738906630199072658769,658573107011887293368511523666604914882548658544055635,281811264752620426343080500552014206292,271180037251692689122361962511932855637,2521395088601176248318687021396449200154801662072157,6101535240999477123354075722644039354787181838289545839909660454893032099812711,329668097495413062167505083074109412715,2571094207769148073102869307113432574164809212794224,173086936721102476723399191274286866193139825902307137590644,173086936721102476723399191274286866193139825959482280023415,231021395015154681690563310004210747916602209484854811341646390594698792162675514440093256124568954,281815159094112616011870430549858424189,115709613441,2183418504076092326793550591703039799825799,69235817621356081910089396622731,70580937397474190655024633320849,6106099851810110820508804674604603281848791119935264527764,27941653058685646477376585685537391329108813039924769009430517224481592729,2221485593785732865226311513789399848195482,412092670564343282349470389725902405660353606642027329394726088452435593233682036528540,68470282214803651441343635545912744591053208130216628677654626318424067438851915804295358527269511882336919028450633815465,5395006947398554677759440548431757324078984678694575674802,8533844848983805534307718579,173087194133193652385555768064888799612925465190351770359223,70580937397621764607614309733821,265863530837507261644136817027384251838,1344001663643647761019131606672297833674544067019380163,2439314832576714661782047267595291728025028,271177359656683338692977124710313366981,6302384993566182662737658610042236720600201913707849946569,22068044119972218018168023154038219,13364121469896076758275440515008726061928750348742854088141,24442983462457586809747188646730808072246564302,302790409756199321482582093226342298154254308818,171016477228976841759180617838366397257465014097365,85374812417503805733884641100555489375874628401213484415981018,302790409756199321482582093226342298154254308830,4480842665627072283405659060075736700383,10883923475451589069374471280060589854799271395,3262538640393583822119065928824977484735790309027200380576683167684077,11010172394684004367882069161307146217317090865445507012083,3262538640393436669619511315891751888160005754785531670488820320572916,13560244974684843428190358614485260698858672764759021032952,22068222383337875112896821497042425,3049090863185741794790090728813299284121082,1676255429109109260498482363024176711849967727086376445,226575592518293731073272499510659325172179370171727825911353012090172930482440388729682976273700351]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 62613114317170276871886831042835007737176094262436087443843254415531195016736716865756837994647435836393663211640592882157182231256865970915386522046620146222808144210657990519090202825624087973308978957267712655193328471388224171609008381484691016632025782124074156482325747382204333626521711595022269020289573454927758055074959430531587173730851459070215862277440599957045361408501736077065913664938878478715181992118434096314927894186915959708877421219904430762037559093451394563501939687338998897692876550578421881772890729689387647500859628776429842770250131432056726415341900124526122890836971181878114085297047067522180604202331445607354731842072767359003079469260082238466546682550737948252857937775987629718932634426413209393653114727226688353620988528732228364163894724833843261694981287876579898389347437641585500038735425733361237996427505294061295043386605720414051422425079444071924327216170319438287747457911142849685553409358629194327747747172786269606853628948485593543727778130885318131917743631794001722354805076601513986512236892177933778513657540559076811884786518479693167456302313907816381338943884346187456903633689277463957205856097251029218348432422524145697968258314601243963160211685441682202220527113150811883130760180579998373939377626368208458114638312980715499371487727757530373098546449641506979824429647250631581753543718495864431401196198091690437743164205315870115980354168449567912874455208950835547333934185417325814532888451021787853991516623637626560038631888372039654695950597432365185901047143197750788176541771107838940392845524521277357595140918230698799787218058714124510188764277890144826963351077893805560371816163004677331410130184212978562784362610176840167192107664311494642938139332316420301501217905424930163870033150802156591879412220727383158403492249420991685039800474376832792602884021390542928461086752693084565306742110022321876542595125232178604818871763059313999871067853937232737506566090874396825953119398625085575702591476715658751044176746355695810355276550455543753538345845476935087856827583580061169497994583261950920067307203134252920044072590719062647836105445294535544964496525290747476083458421070020562783702702845816387395030575830500740450718097018678857921901093086928334096118110378906693538670436673926767387152744862620461279282470179306357998864520644324084591904448698218463137598292697467708893799008631640331195354025055689947417022809276048254849409456073585045240937657081823738780394544707381844273630644729801330674328657117815798822464494872336880701984214905769292696822984203641169807353468548064635424176357715178886184220302786127108320378019560962108948174869199055258026784445411672393619068298850580866873263732528156797815244796698009049695393313275383390484777826700678781906775998364064049016273999675815329359298894940433058038315239056436499205226409920273093389281809625304113436743795598805951175378147131174508438184210030605774217606916820248687847845811704047034337650711525349458663724373646476666233038539270593349299499305023149083108328908198695839642600153929237668222417417627444175649865127091739521415162075997982850272691142588016003846827123235490833903546650627280812541765679308866362507050556670520123816979529667153331215332116207946440860332535062434166377315284520151841698540096315595197800547379006379383506755101163059757189187525244166957118075694068816200717641738663003888731928985108397263407278034028297729897071499016195063081047821685962309780)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [233962301257902770029094813657891575328,285799435468286850366381116358019978789,8609084113712498059213714584034211316054890024,34400957516636542976307060436866602,32453915545923812704590622852650539,29856974723800044570495403303638573,80553924677041616943078183348073366783196692958853518541100592,29856974723800339592255804840253010,285804384960600704945160139231764878936,285804384960600707011213509676953441882,1200343727941772671467634082155428746525711697241708155,3644650234838314113696827479677,1676255429421357812214165857122695000002494925193320087,15239602722981152996684781457397078656179239579190896094042011274065764521253556098734,126446507695,637617001167834145900159624583708732914246935519172276,27585225986602111447105068570646197,48615614181659172022633423147729233161625283216920149221185206,149024513021009330184012490262009893361534419689555954118370945655921088320618415211002320464684193467,2967430406040942752696154964602677319800518,2221526136619016140598567471888444362069704,3410846320640411321415624369355987258137824787209221358820349718206158,93912854945269351740267149816006059761898190477014,15659812962783526569062085198845674,364887933359519907732695522460077659888,90989004122527889765097938574527782651182913263345,14686197878267918539238226717284094,4480842665567651161519960793686439204607,93912854945295937273936590396543017365903371245319,2439314832576714661781899693642702051612424,13364845814587690340936718302864637510997961252926511748878,34482453593764520980073876500715279,32453885830526723620927572768200465,578199712603116866558250497722914579,8631829106262572350326595003270679236843475187073389303574,2967419105087613117273942953059006972073751,38803245693227777485462886108519046370006809,9144291104124092714281322361418524771614562074,4736724327786591513478630894235364529947,4516285765982884989921915049759,37212286064288032692953225855205247503406882,367550121552175152984178522314863154980,13364112482025311956200976053847663571775961748037631317813,13364112482025311994312601148992771479673917780395671000892,129097025779880453345591807229256978498083145228844432748834987631848224090812811618607001040642230508763322177,559878120757253355600389289494288198,4601143073355558255924246935057416066902,10873532886597478226452351686141013654848954521014883009469366769499,2497266305552110165917420495691206671010538245429089,1400966981459685726234782632186998931136631591185061730,3644650234838350151290476468068,244591987919657471765626490882205587302,2047259024915835941527102356384795412043623,32453915510862602248077800548439913,29856974740725743986936139547645802,27585275504202649700521749582059372,3367343201196612512266693285742,34401264523347696187571032771794799,32454242362094036470997618780247920,11107018054345552216776988637405097132108650354,38803245693227757678422257596473444929017715,90989004122527888791344183013264885447252287526773,218001829662727834747757170540064905078,1785882288252054406883970969004665204742008,367550365178822037176870511019734177657,24309140885626566414948164072607541318466508666,2592645887537681520218796535135276702499476103694300077891726325120813041633157972530870488086086523556550908801817089922,71888038090747682317413747382631884605269437381607447046018558961965640525279323257001489444520159596060177859180757096325,1060869583145330332821408766953580624295061206750164051216223960846908829899361295563485878534879795010969404544902,8424813521750158885031614343,2967431071953203042390838193902156728080264,2945653000470262980729182219026523562547081,2983764625565408088637080175058881602230154,3005542697048348150298736149934514767763339,130748344783393304833951598273830015123717049739736462351690378707717801903482353217631512688592519473764865932,1057562835188784228823859182520320144634959466315959798545861331998574664705880857281970380607297435146896309065613,307796251955655624590785868737170799366794745742,37572784662474458887204366086505833429833618,5729406675551774118466723219812135064980853494319349078561628057606035,312487688095434624273105383149390311809927083281095093352344944149410891199567114621333025706622013173216109211969152291575789113795778452,38312214258677607993025849657743033727031189,6242850098655195998223408347824985581975899037335076956621617764615643187255194,570911811031785120832593610996783005,29856974723800044570451415052883870,34401264547526950503678560564975519,27585315107403574456169878897956768,4199373111055454801342875604898,11574627622626413577138902437189176517571792454456340912035,34401353679209779051058353301919652,231021395015154681690551548986508367736563842622515633777494594012361067861647466164133792281892773,232489886102350307372198126409499934815353201981635832556833185117738843923121656542274578716661670,29856974738309073029397391865190311,300704163040346180023261195068537083496918783912,71879662701053972491711887371692599195270165816704684835658389945793023830301460725612786885237477964249424858702466357167,2521466940747445184735869475533181681845990113253302,2967430403525418814597585341019595368929208,547040583436076213825591838753265593,4199325962653197797241613719482,36347989610424589054654002088646587,69691383182590831029883487754172,38803245693227757678421519726710496546953149,2693853041988778158984962545598,34400957528725801154438953674446783,136262178536884356192017247419265718208,2047259024915835941528430521958102499760065,29856974733472189069246165207652290,29856974740725743986883362721011651,32453885830527166577005508574844868,51629039853433355768014571862809390019453369596967606851311558,1050918240397635589228058185174552110176199,658570184008612631562431707572236001384404617853147080,22068044119972218252357406558820297,109478883081388660803792398728524253986101138274508333011277771,659898153056634926764237640688295488628917325199650208854515816396,9813313462074177831624325170201833363219519437,40242687682545539815369272567699406,160191122384615196248673521439095396303,10348721926234308461267340090456555951942277072,27720594975988344978019713341515456845696363917570279337163175709941536721,20652850137244423377534848086632346714016516336043268050,20652850136976814435152480608933917209301020459913025491,126764632968600557524,69017936546041208619382311557077,3347538578714851589891679164375,4536115777825355249546074101721,364893450630520635944731459762251274203,362234994638950804198923845641690585053,26773998929513734887185240662579167,26773998929514030035090420015405025,2967429076082324593615475382930757362554851,3010985219048204716938787332682023693621220,2945651004599344926335928168654102345717733,3005540701177430095905482099562093550933991,2853042352466709516532161507988537532848105,2923821084786264716932543426334345320830955,4199373110760162767775937894381,8073811773133933515080201604500791545171810287,80553385211664795711911521978771629424676099982355438952159217,1339479681550923615211037370300354762119155,1017796328190263517451947144930920323470850181652649973,398259111376169900161018790139767759367161902957403898228957616118,528804409456555926625603736955885559,24665952808803056385212735564969915102562195448,1418091169582039409928548639903269593411019219286009037665966074,233962301564949377948124805230182111228,24621389435347596529836554104179475899935201278,32453915541088109462127916481746943]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 301176975807687449654811578469236808249766008776995597008355923371719392009465035695709726371044572930062551811991240918185038589724147815837817810575226143199496888185664934511538772749104452513021689890305617406778343747910387904813604475169768969249937664003087298940164707286688550115430241156912808426219358689632659394485397112519263328500353530004658184752876427070229136584849299486356160842801695230219155651003821668810668615008549167646768557705143813190163909038117002066227249300802327619989739641969900219067684426733120622569357344309940398954825815401418958994047760385126290022069087817429274526944451936128470235666183296333956183410847935877016392818806540821694516043711229660698070907585684126213900702739779005124121687005729593441336077677663114382637114540942466057858052844392639487389703851465989140360468320213362737939073820116479957632778151078723001195336679952195607616664335008322585182280798811332337619570018278375350468325617158644865507355478520669094097502186862016209018477922775740693375238066240574237050366730673966187712416662837219421211693571338883308907068218905247440874920210447173944775474806184890611084391801175077200612937404628680470148586056597687985066686499424044727549770969447168415651630850356259762640481973820569739614254135856752253606561009541711591945908083180599785498622862570711936694130455445417112314849989468612986536125968565390966628708364092296559561259194935149716658387038816658790687525394078218616620344946363506940410297256218021597320361146003950224405562655848491219278315372593546421089368785712550883513878382726207859470595634734357707892595707715163341822845737508628952058801419879399340933512649156993729205735564776879141997570659972983284928248039150439866940879914268906800489924174626104123278847367287762808497727904722200931331643062928885459524151007717008584087454143713108232260629158302861256543534760961984184630074064960098848337044819225254018338412847555833770360994732784639013314866611208589028774149664154102695030263959147756992386491297937463361506934486798754954435292350044740074538849042314560805336624650621759836685335046884080562900539858263792594485580183175185643592007455104988318734770827664221631154245036629084789111537684849160595169495427742701263974237282648394020088078418161358224300533498219455138370480470350245580311248341405939775415870388475516919511735134837835299192685713989447445194748529649059580432227532736495193320774218763820088116095231590144737127637749821933967414872089949720567211455438104237752401438171269142146272115315263058731718746572753703663400865734837387364670324363579765137555132013601929700110277990234302625245538293685705585003312704539256957852121317722062241626605882178399915882106860513142524519954746185604484190831250504921052432004012813056905172845199018453984653474280577478621163723347959253035905291703359599283339637128196117744107765910494778463669059596825871449296639353366282864747099104861852765894655914817120135580809962777404361000989934161465010456090419836294585593829252434853270694744802077305137856765497851378226106365292490115898700979175421055999509575834354402639069966547478890234388451801870069456715762897872205697869561470748775272785960875818574997641683661284199942925411775305932721526725684828451999985109127644564003480249734040327520325848880760286469241077622004197454118051546475800173492791235719371738678187832938185872546903899785053077513680570679496)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8533844848983805534306932737,93025709043655674522577036281909196762384581065792955616323770612815876,229552903927959966849880034107515561990397350240272230275245736065719126335767773187605057304107030,8774372888330600490357594323520205804866294358698331121307186167562124907373385863710402360894467080113862554679351321,1060993964175713635489758651144134219822450659055422520737144149838237375098492288695802196751250954759156428544031,130748344783393571921972607589767333141937432773964645418703653368351185868227139638859705284956525450697480228,130748344783393304833951598273830015123717049739736462449782068867550978256928323948770577663254884004772550697,8774372888293900036840892273847723444942724936265127490264131593787017739990676043071812567911281352270840268350134320,4391782442501055359931819610590115108914,2221506862813077259319000716537446445881396,36467540884518284806429687128968093669365814,12848960475441717924639210811975569468245895325683843962935,69691375926674459633988532279356,80553998281725641294825518450275515078331008739339714415138884,8581056795392819461674345182996786933445202243962805647310907282204207748068202021510398014554760466082894990912100423,8774372888348950725592743591091642936725201338282040885907522370556079839213883711372286787898949432821683027131340873,1071090440467804260428426971609780180383774128805170727910076197041287797436140722720235102602687407677150999976011,8663554745866506964330742040304380004879170350044571642404566514717893429224579945950844937828607024046184457060849740,570245997723575735591004979345411455105115562485730308006539874645120441449419306606044321220775137483916211597475916034447439,313898260708782545712209878884870376852080662615,38633434257408788928566469854291626904222253133457991933840354259253028304430554524730492468812921382018419365976,129500681536295206643238374872263259801643213714619635158197537798621412781310859458552122449624775838690023513,69691375927707477293315879180382,38633434291008514443785697715823026541134625916699128664907764570032382525748909217871713040137655492067316570210,130763225649101573293493790407079405311486031398691800179514027386449804016628680932511792937576962631663720547,323717222155305449740652610415177884118082565402384872617655976690071013367454266894244784087363478747052774161417557850863778132138236010,1071090440465561781622843194602681895188826777137305613603886100478009564004228633770847469935232688608835782416495,581401317196911030281503079330872271113932465092059843245701233620577893959616993316717957803959159265465847832151273402112125,581401317196909978116064563242139545365447342748440659317783721178567556217170145268382682971581891566937058866894008016279678,8774372888293864197096394060344061247289331925056465328380891699222088357573141973073874916386751370495258231893497985,3049084216640055236460821452539610069571723,40242687682545539761317280946231436,24665990920427745792970289903944241071243270289,8774372888293900034653441210638574733161909669362192589538144494875863333435244649193091031227196900248549503059204245,2967427747260402916223941404964564476467351,1071090440465563968873567977614606267691053894758670966773316993690445989774835043723846669311155912122012805470364,40242687682545539761260105803798685,1071090440465563969340904777273142902520200410458137482243594953770758893963950994900296549820774583405008337868960,329669233399483757972621903179025914019,2967430405716394486055687212578685037156517,24309140885626566414948165253199162035877812390,281815159173340778526134768151724005543,1318096325729566054169948859320747598072838818264014082359269713,1318096325729566054259238953730192214886096858634772890458888532,8774372888293882116695503788214837224048726685928095937231013912523544021550530772316215166824700619400951060202887512,1631361387635002802742304345586505555779840617553238368,71879662700903225407960858091999402859612409793600835541244998598841914604302710712484125101184965062143705814610219211107,4824294660602822301122406840768163696511255660932982246003802665449594615083122205663536566409021784046021975632981822833527200147,71879662700903225407960857724844030527791423404554675431605291797051368156456369143253122085580210986733998803748412037606,16771145932110041086798480004486957694621227495,4824294658676219343518115110549616984334627261343940497151419781083178114020785628566798237777646607855528210152873390205235730942,588901351019154386333926088679882140604477729722588223420416260007629983929437556519923374641205604012459255991041439490480639]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 30764991014392967583509541077061391911291171883690344245420171011138323554615021517122529683218270090662212375397149782781474549819321010606280110805054899296524077436551477363044482605737142336541412293156334414911781236613451528145890275571977615063299052401009192697043194253489766330228519730703140402300015124470985552377534405040129211836265134004168035962523334410245852157481901833659307970322666723126890364548809480071303298051737505572389086284214277031806079758414569379001331127850418906487065957867617686168777606646663904771678806580227530534467822025904946223718992214220628443583369286357715002384639304016731469497680072593106001460072015696466893727594377399629579408138886981382499987696473599611632004697885964121341517768252401394179988464019616685954373482465578929634484542905741601545074301590830054521471005785922424507136383307182869132993705945048336044553086634727818277835386784755873412747959830858827716956594435800310136994548376836785699119797403059863284950801026468187030159030117735610753095808973117564482346990635788554874058029942470088335659078452024315403550190678576774341598523717139642870041327134894105947838030834626866286943802796463476473986333672761956558717116261416826418848608099163477052224361217655618431325458583813083551330975380958847929447696929378519966104977471295425062444340188913513554424609593750649519889607663926170919313884870211991748521484018474881300260374796977577984320009917384867446038774533179713143582567680592399061914515060323090916255580713088729103288098707760034773578345078062735814886411095755117804070019513715501273871827385700323927621633537192874537001855798649005346311759398377620630408679368271960654817842116621738124478932841088357611500762871036020176034619037965057352630672914227846189396561911989230035024631058812316787812665163899888405169494282272181859147700390816297958072844737501796141048035693367652812014937181938279728063012243323152749488695196701089819638040928759362735223481084638088367862582969333523722321499000753690239672635393752165820247027132160772728833894456285859656962231246832632044576035095645842583555044666211063321572538409559479192230489752162657471720654620476495038696335023565179785695943114743182139554305201838326004814583999995697565012729849421765782734503884899316304277285815854635892385624631809750263692370062744459897421486342208631651757547706558871908817489886647139669414458745582542149409566018413516299838899263106143130716586396513499112337470695251291588473220784873604318305902150002666831246563590916415690504340420052636638260221227952969644382510660458329908416980729720605955391148143322329679571479618920234306791702069946307804092557980453811324502657891749428278173641791045860186753923228637060031218274900073334895973385436747085605954592445311741442254778668513167310163317516735104864220362184814091999416422332706127476045142905250733606527863405023730519742857105986)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [70525617059532784101078764381436555860337503246863,8774372888293850757807721890239749820287038989813803153272130346319747089411177873932265879576547176240134385119107641,89161948669902673846062434583161526142198214662717,2480176842891590819779808888967119020128072613599806,8207183557138646914501286463,2480176842891590819779808888967119020128072613599808,2472506591164683164654126553410762443638145026202177,15606611637302476551234677261787748204745051554308276783140041023193689000572035911166636509662618195171906,3021868273832037004734225569171607451179587,2967423095124686850580085631982524537346628,8262797686615782008771680837,15606611637302472475670754883586215741387527991111492159900423737291813673051541586891842208931949769235014,38633434257408788928566469854291626904222253133457991933766794473291465639229353867427277627999221904153606462023,15960491306566565531488596520878206763776093067562382595127545553615508391980403892558735549558753325062728,13731884475261823062003567517894025399295959209873103755849,13560244974684843428183712231067899646734812616684136929866,15239602722981152996684781256358168654894036827261415761588607724347120700200782502475,48615614181659171978015593214880724070325289702023460867381836,302790409734931267882000147081514529262862965325,13731884477819763197658446701549087215841624126560560847438,37212286064125713933346909993214386425141839,2497266305541217140544584393113713969313226487339600,80553703991697422128367353965500521416641949215252187879414353,38633434291004960061233533012653261112748917305282674392360097282752864818887432592432906649526083781092526103122,8774372888293900033012268840026278923573336125567901545256962235488639249580468668007504814463407410708062456164489818,23238612482852622938003934053403255117115988573,5476880083195710240937509919326,27585275498158020602459598824315489,29856974740725743986936139279145642,4823762508560787231064189718379907465901402853622676694104182810290503658749563279606343667722428404614475965641504367178560936635,588838196845799222542015346481922298083667340530111901135764503209289997405952548780071248501272978786199342759021953582996228,4823762508560787231064189718379907465901402853622676694103741071534742509966683966464276443059757374649111233938146811434946894614,71879662700903225407960857724844030527791423404554675431605295412760116299661677132837914038553246185053270676799324527389,32453598575241921600385743707183902,298741697466197662750245778212865634461548649250,135573314339,3961619713264771834852264876836,334986307780572511162164447979157330725,233962301564917945138891001122389859111,200727545010051708318226468935083858729,1318096325729565688794539526595018076862191582042385765955115847,323717222155306110947948502255397279567462826659792746105028669813409503354508275464954959066648095852706369021948370160761523722409581399,5437333711378062570549549996978,588838196845799222542015346481922298083667340530111901135710566857294414130239531356092259946088354822713154041282189693393857,588904074485822681120329241407133862531063936834158455919063235452542327302167287016167218939252140694913906429080687282854854,4823763748101279746253890810588847909842535534931151663835858678383475742551568044520129928249468068484300442085334669379588168661,2651892165340849817382000134601140154948062216958826403715687761378832999351551716180625613644214994029171100449142901261367296577476673772520,323718680583627490147559039199238569818903269303292361671034846769329854844460123242130982607351509060066923144908424039869446957733878783]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 123336136176743275678253963765213686322123762271144578555834800395907244770983317953990939276616215559720045844079765044278196811492132472507899725256146909857796974909157553041910965491410592397057474942331392792522579308819768456024995679843291892662973573893288568866390210846763070475418236468267012057956085829941219132194683504980233066274097008093375309141386105457574161971710570293457040193281508668552839562248579869098304864821990211381569823805420995091404977321078955198826447287908103751165606633511666043436298163093114302641096365249360872257988783873916902941751349411079003693750355394658337124461738271460959566750762018658945165340880791546464776863574411991987812151916182500222895940297872812650902111507918166121101934623481733194508548983368123619298560292170056378682374729848848944072502115350790734933814357475993176753301271896616430892625350915718673162522084062555341220529497313229789328147834623640175582900070869818764470642449202340241139245257593482730547279221750014680279941862433214868789163662721483127885604109445069574115850356648743253932725979883359380077067038220083673633117533106438587389505996675356675807557548834805579690506651131231448851599241386705469669594259629894924786235879864061217104617490447789556216787035693138319550036249696822406127587777670064743206462609548420171540347977425863821889237035604894269509150094486534251352533498381039660761852415536122588941173138534100986251474793055247831771495989497530362878800002216943884671762907952906631842514787188088540906720335359582220282267958586437883727649168589139523097408025904046373051485268547918518182112120504121584066704084768602950804386900097998905867297354797115880298920819390327144807339507070037072594068152651739037783963775422865388236567122604382887395970816168814919797473535526893757493735557596542710385660966042441099356684115528032567552982034744425607321141914185703044972942078680384986844106007751020437401017619964211467753139535631346285672026702914009492586539474677876136296852568700559482024806174996946404345039346492759193351004823489837842196326993027590542276195938065547607856907505149882096355206957087370391207048818590660130858615579787101559136153505666856326551736056726751582227743141473864586671268867479551700702063709591048330287197923711791261988851989207425474123625531219601149421520697804630540934209053844442203599497945056107340416205240451143032442176529730574351196844656153058847367722948316577132157674800233365105931549502276349218368848241268384948049522610003101979592151604762159610248408880296330562158234324192798691561884440685498909767863135378373079745871219483755141499297210086853328520765287289001860293165752734202480947157389967914920417325204920766353514251470327578806967917910832613506267249261773696817025604359372586241506757686057503931851132642481430093515338721162456807892747252402646166578618751503809187250025529987658360003867706176595432642643131952288018)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2836760639152245844197414801101910550420725,372202663164069242732033835730715385078,71879662700903225407960857724844030527791423404554675431605291797051332236399833019714193706253398902602033697876141514067,6140627615731249368798685953548743061282534651486879834157234920632790468894040,547203734058751621916534373034401116,1037271427273615028858806895646173713965092892661343885108583309848530992316309893985595965466084227083290873535846,8497327532280552043631406590387508152158234421536580714023510662829282449551843810662260010227664709951409870216469871,244591987919657472651088220817162935664,126620047274611209577491076128683314693004503498699204725168860698558011733592011429051164631798140453420899697,126620047274611209577491076128683314693004503498699204725168860698558011733592011429051164631798140453420899698,126620047274611710199452620091983876026216886987476064734041288039050968071468844761799394469427052085160025459,1037271427273620496985618853175984645220660686714757268032577390646203638273366918702918460212679455673516915006841,366235668799679611102213817038599923252727516101314826598579871523626826449176409711761357239188578455216413687946404896717249920,762068185670480891868164426596061123648048096508855248203719225346335022469,8609089559560083567855416057241946095277055369,22068222383337875347114789251259787,996467079677526591809877011977851366022540,271180036964486969688920021700193295759,37971087504197098042047007650618768,24309140885626566414948165253271219629915741585,282478474928658755051396314668097871250,37971087513869094894774399753919891,22068222383337875347116988274515348,271178820010007230717133407032022146453,1071090440472284024120207957896929069424463053989506944080508068948349516235045025468433564576113510643352368946582,15808188664098474845170326136082236307119594529495717458542128968956011900114279324600059641361134874893720,32453885830529675334199533073833370,27585315118283906832701541470313883,2003697565037893440706377970174856447565212,362233777476504391001411351854187453853,38803245693227757678422257218138090881064350,233962301564954213651349196349211909537,362234426345247027546734564008159649186,69691372300930018442830211554723,1067783692509018138282358985089471711880325554390174159792806514948350097927655911600398837599694370663307814215076,316485093803652572265706463805431774616154283848185245429482795212648661650192170823862923622183343932941499176689061,2814966616771087183193542832953711172328870,2918412456315052476086408713612968708611495,130748344783393304833954582699034269808853754409471038219251941254739395201122053738217128644354731907607535016,1071090440472283749912782580030895064944911017361414018703678240578713991195323044919950099178173788440845109796265,8589247504806682855256202666,2891189866961377399009338745018427251695019,1067783692511258703243558582929500793849229167776307812929518564756249093800543569403902238467135530674734722293164,316485244165468877230121019791557424780122719318487526273858515722647020471448091622891160787900880615534022038232493,69691377136633296910143003401646,38633434286525469942707884439086168174519517033431774299764508657706674081144957661690395850714351752909322034607,38313243082525767351176026633343068502334896,316485544797274186185188791031302588919042004709011785713703216606373529063177469249367346733451548387077311105703345,172547492304041200809136365897310727324770842991814096887218,1425324181617152418064681934387943848259516954235046091648730302398842797444891272721247384747673836605666663717178022373088613735859,15446748215463263576591197403675602322852285096437139521685019299963203769492512771647295188030612759604178197972375277277882583393344948,1425324181617152418064681934387943848259516954235046091648730302398842797444891299661837861110145235703862658023251749193700169850293,316485093693564638698583561417880456848080579064245614977017324605177079295786271441049759355145795816402682445405622,128624276910164540265896841927230940761327327911352,8774372888348948479285514944505935361296924729330706362838046249272248774866888150063392068794094116964846972960873913,38313243082525767351178093281168873294503354,1071090440470044005170604775820337622664342573083292373206443591043814002094359253048769938232792910947573502680507,38633489355136008354848790911937506506899490266731038786513366919935410870133762134599290571241098410840968764860,554506728604706362029141212902038973,95651750239144212865270039415538147988153878873411308347020161829809455667196975150093361036628372150162087709885933510177484514869888785855,570911791224741243513593725497482689,5909961374666749822463171379746400823498030195015873732034,8262794439988825035890597315,359572238261548639196685206006008061381,8663554745866491285023187089958095906460252223115619076287588167610446777763990840168619475499967109186298407228120520,38633434273087001489592166332752246277433745361980284003415666686177599732937857247859725373753934738670932303307,1785870989814090243561679597899646721170892,2497270319642683110863126037706708514221231058296270,21238955111939999707242829566521043408346710380738836812678598184648510611669493891441252681097821880395141699472966010641877,173989520277012480458001410118524192074765611549953924914270494092432694861832789287029135614507099585466518561758680529655406051,6567433830246167503182652162182636656718747178374875299049808967108043517267426401207817467434900966789350289769434461848547329804655015092481387486681956466350820007423]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 219600341861015833768072415062005738027065702547309644734032095686004761706953068116453679587888306561745876356457479294869467476677409768094569595617263963295875771045088551722693102643378079883745435018713811196598964440953796360961130544339417017632111728279927555211546829904037780413050439271954023370695684319258386045532403969968417800961771181459574831111387852960536501336010659734479625704119470369620558765384108675229158155920378238257633399276763861195016744592984378600489398130907199048668239943564571867994549690601181905043945130157017539763169744936797197746500454637226943873453838444447917893481423437645018760709572898980336302002488822406380980699601246766529270416071415523398615751545357370203702651760114936306088591368973346805743242626056539608244360661956580570824305940100846197762221396482114218979893870070494987044687789899070586672569696900344800869145072695805758508871220507947105191196566629162208961617996080961474624134083548182479505039197708902328508058325710234337188179496275983826504021507792906967060747953384204427225747241823337160073399228545454980744865883917470304896092540895601005947808151861258099349422086690171668967980461393294367858803320960783951077116707090250406865937464392213507307522802019204363571140953264331969932044360433893882027881025254031680112309760720379411469266791771404316979193677964107990151519257322698385971659656785258760483582459961764681424537776248013934150706951262815485405259722041663561122003464130854873544604948351088050348935280263568534739484031210116692087790548323825154585941416120680793039338087097525172419388066530685819593148809571869932444973864955152258342795270320522789744537844253236426034100431721928748350167082221869080835450969315634133086125107240989132265454348527859663614503942125823647942877502275881601170404704178168990645228852187415768101631889805036624299113291821495867658020959077996660678164265998416137519363266708847931358179836130618041916218665585735632400519506793066171530222029772742299060112661426211555676058651438787540954481991509907288044845797720693608638189108762601462301146819925101643640664357424542927408035912791077087944748433096148878814278797676773475661826628690288838431632529061221999630423681839293545110275113439011188212016032312444354557149535837009515057616997117298668742311420353285937159552454095089290454719980600986121441290926163838859685317756690766262991865244717931336259347247387291204042640390535145401754374686270741174899737640201324333471326451380779752769188886408057057721982391100523682420946027736424884012575569548249528746924806227497390397292419670292492795406717113334897523273916451883677558763988363867799966621324798008321207305210133283617787017110692108694927477748934027638458515817596812379421380861454355525188971792184294048950819580450232314653753497705240901745080017947657294032997988666076204975156201822504599714753539653518301087205385373736673048577099426970827013698077534831764048726247959160771091783452310808177775588554969438544545116392755300344)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2592645887687988288074752839185657979171955757587461544785953970140675990208974558150744017117662882007131234457054453529,2592645887687988288076940890938179994352175135349523341481287220036468756646710013409538995561497637232258276917482987445,316485093711912627626470758713331427597714753632355051217029468004997413689866976112142053144072429546794503066722235,291121297022968532131775440974873075652,996467079677526591809877084046440520228822,11196297258387998780161905753198096955075469288,2592645887687988288074752839185663947172224318462402153990348436731195764342237343261478100184323420134627067697240842232,1363493085783265064759360484791916463841298901884865236334387196,297762730957922875735706873931317125119]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1433422578016439680759592024488567367412297091059639994159628476168132973564037384177942963815570203330856760575858064617366045282678618481636344253978433944058750844902976562788075600702014682489638324775081647448816351772503267302223740551483993482115139047575909891380563556280690355430492688032967469798835092005749757604394503225703599815822029264422723400714572768395647070084844394557139984784320395635777326960213957131796748306666374057722346702673168066699419563627564230752555877316242517618527023507642943496382312659640710920177032473308964866479954970252839421572520731785156764665019785457938717421614980590752683468574392372905199658684875474442953952525184617658635400712703177738034632926323348659696527874795594600601501958530872535701231591866308439422405385959586579614618007681540654936393848426408362041056426547102522164327700746418393164524108071942812231690721337324340846992048819583245230584588693169710690627361343276704179754591529523849964642223750502002769209567654210463806061251391319117029808855018293115987591450945785923853563058991397499854836488882156376903425922679804305086643882754083220006605450152281405527865070974650096317373915095658847285299330001055683405155201320335213503592764175939972180183698174171164641173239052944134868288134805810369965115629257014409446287388408904158067055230720824601301202305843051368513388731726237643964032751145980965889615526440294125047588756727539986317903161537535548023063697047512145686990050839135001039014156719550573467309259926785285752690072272299483331907279556376916902376841243262047876902605894199435360676983361026786337012025245034382992917930550897543299606505600149029031288355046904259278352545648990930705724287453026467370140168891883457582136952064099171812166601607197074037346195674334597773047674698541823773364382557921229681514054199073082187759141891584370655318362117053685343422399086271784001355253097817382049857629877165580530849402735224605452179837641786455995522271165911568626281899981596815273219780171104726660850029107479424115676265763628319559386332344471440879326953906117810604022646271693862969861463226229967654183271679442002592897859500787566012323033771600232022520211200053799067620149138534003898527184213522976892911182128099177729310914266363257909639352572781661907493524954546423018228280728821184808278847884594447336329230598744531094560728669291927281903457099925955864656369363267953346094588683916446213479903742245765303277509373064935083016855522241776884077187279822812874301661322991311585764349131111279446523475347270193013126335788195850119804841245363809873896693085360631580859707572354621069971830321923197429291512443772234518895609838277701239839007971060845892554633305182799800595654939555535437353670352697272620585759446436492314318255191500)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [316485093711912632821625102439655515035639130564875676853754146745686525182973052369378318260885898855741895422877752,2526486682625143780213947225525900077788634441003659478686665515827668785678580663937858517554666438843033454184554564689409821440116036575364,20696996766853666136347597811690076092843929617706003217656396344089172652584751475097489332109975734436913483444478883626315028787296838510289053,271180037053622282836773182719180677278,11196297258388647817269222754225615856795361450,21238955111939999707242829566521043408346710380743360162155120261586296285186392224266325135884780441482772423988477599785234,8137784225683388289771066734215798391941487650120622064815093158931115641030243322383120263999601222101044465265385801,2592645887687988288074752839185657979171955757587461544785955978960428717408889554575218236311269605682342685537334305194,21238955119330281180423632293696036399138034336316994112341334126669845910904027992973586244238809629387155384715086349312484,1176138163740573420255877373265698418860518,1333503917981144007461506683749301411719906946283480322536857887831792693067861367999517145534246331185092938217308891685041596453774384378736700978995707,1370485924470509206391762712883354732857971057352292018364850830583062994605141804255072297596294332538899166382662392277500401177167591809230258388967935]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 33141226075468720578099683051940672016059936814577692169905278124736900845261268942838183365570085116060664077925673749291426972702058532847532100287146504089613931254491744104282006777709646565018848444745225860853307379027079647768174858799634436630283203503533859979311573744560394447142781002025853381522098408524175432465307999403893172898816461434714951437099723505931856352024623210992033038512713298617767021206503254705827412335072633913311132995498602596025515855233965728036403263296787065442607377664840841436540611602987598629588805890857955161332883532104903376004165239870509244018295564916281588359166984790371317706985435867389717816706332184890253354670574117496879318304393445418239773864286183124417338838931235815688180244414575562301123551230067704873525266486776109611217583527892333538959441386782905887486423132647742502917754347302022214818431051611264761346094650886705250735955466082737375085798387120552438428848664183550862201731280690731270204026916160916953066953490521084918040575168768656631987785436484122497123610377977313357199730469104276278788864216805690163472190007016311140437274567820812100278535547675805358784832977938519712015239248278137888058818549571377248661225020848628111795387551691101959288295396332264009306605188421926517018678572890480719913977971541892557848971588154179559033444063554711829307221047086531512016696800884387547251544994981825041103199905743777536710297201192158432852748572444080968036747752450687717421573410689867118154124973392883082172154647396169536087127458914638647013825892441377206996146215018034631781990236768334189594714067412946343290908059493885747143253289658057444666991614342440295392179698059138872832458353864478441637586946989316077664230087692798584007110577652436795257736696327094497141578726168134898515376149885301320228834109313371397347490979514710845413276398080591803770047834023929665859126050449928357895040581317819079754736905405283432841405218040290287910352557258486512371689567008624392911874997826928906404628343006328381237473755116118431414389797040816918109926418293122477245187474126877463661868514663094017477640531583945100547929620597511942029524445563823104025522640095180190976680864585590252217901311096231634553242903895988736144798144195723029505677044149639553998718517485827467868719048871759827096382866271770607925969225912209470509004026137835110053914464878633506958789043552226825717178085225771118154002048263485800856977025849402002955135978493814077098835741005989439198635577197949187821497200302914599837972911643030496885706514754607759494165927463191936249316994313129105018455025572795328109975584927522981619599527667261986817942330548112542681094076960714273022188145577946979760983233482188162299715640985331106487988905748952315873437)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3644650234838800511252675732023,33103031866896808168636154989257499,32454242362093741034879657877709652,38633434291004960061233533012653261112748917305282675397186785491416410710043294467586545400988660700578142331748,303081509101033622453000683732127032165,126620047274611209577491076128683314693004503498699204725168860698558011733592011429051164631798140453420901222,21238955119327876217732343392054389080409527268040007988912715572134360539650529167089831162627528260786121566461913391539057,4823762508560813089082024943695158591643005877403974400063580987449390904219308341811166326848932558344970029175864944614749348723,323753692702374341315522735784197540696821606997570694320147063506827693817990893053540236910252954674270135113107743036947155648109454257,588838196845799222468623393777976828010499790931655629231402427661354256765509038592166482814186144151177848831703082132939709,588838196845799222542015346481989112870653879965323825227138800362170589855065812776101485745193127935429382142074168474182591,281815159173340778526170805745641300928,4452120747863276848572095985374633141187,4823787628748152296088877189223201715746346541163031414019309144943856206582473657566548532027302835305935295104780690633043059685,265862476152238097264488883459977356262,32454242362093741034879657877677031,4823787628748152296088877189223201048217797282964064688173221605210883288786567837644147591835583885851481234688509504999525557234,2652175905933921100443498654840096372834875846365134023758992723233518368654838463121289741682931447790414879426105663977492055380375013270527]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 352836440046091809279462630602916255874283043936324309027804291448286704426067706286908260529523132863919303809069916415049306932592092490230643902911753214123635279181624489796279069455561031543743536815733792482931963993720047409904313499934308580296350684744686183251122747289865506565637664536893195803887215657031207644116447718483078767238592258254144019698216363292615809012703464412065207087321737717789026335021488860674618316177094841938712323318301125391795657711884767384833127460626847623857927321470617629182559657493167345367697434166301586720457459319136748442776008463964936257361722727978399129124782592729693771999293581944377616208200468748777815772956239525028424296094419631405638878042972220218812344357162123790601025813113267053041092816346806041422108171150666547427496423389941179432793156858287680791097219446922289208305160069898808095145723811245498414712595752024076288740137309511972819521567479518810745676309535692614443449388907023007160875575095408133196736815570948586707268681090675276729708811727027500227372488251584624292996389962087379815330298363966383391170056074232709277373721806759105084227137108775427159960797538704902764984636175870264719821161417733699801624723649944308139953418687699475705586146168440713252468547130162002438479551689116266558437957683313051070538807024806165016192507068500800227193085040141785227525417316036633417631568241167832661144076933414565025292747838631487334841312190064920595418029989739092883865037311536726075513684409111443154029968641224182503214672372777715180119352085758266249753296511867661890978859447867987984830956792948678187022595810770016777067652694901969605155239899205027261879287338042522043027963704485108830899679510522678628972677813995209431824022639008668780970684309849396660526310511598665679181225569921835164481748061947560689090769637367744596653017537276272596677746717751988708732245164322825219461909466506921465720866145346157055418832419766340345943494696921274537836901798040224492104399952714906445392987813601472516011953635880077091487438226546290159434640186713249368086392621517523632075403520661733468038565096386031886393342841516614221103157475570784658594070945435701033149627232519053976560141949320447204346994009015181558645670659560144231466666837010986785415013061670636435049810819825222340535061008693127936446471456550086997262252452303159218255411057966624479566129264532685036728246631501154920678268427472451114139569416656299761731849519170909833181116839033706497987415498270547450696544793335985094809788487448110758818557604835326684974024288765625958505060540416708565234758927726160659661193634882858739499152802842570710762641095329632869338706026044185230580358637741992453067934611391769663829728581155901671106801843839668252090991385261457725195740)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [71879662700903482286530278360885842227980255648321726007321708994104449297799521925038404754294332446046945327415633749100,71879662700903225407960857724844030527791423404554675431605291797051359176990309382185592642051462258916308119045690991829,4824287304428561623144260727512809864554969489640110062075002722628803380985818329717674670564402984380714051885887557662641595720,4823785645580245923238731092783426495383229850836274855651247482374819206434233129134858055672815343129490615739349502110992541041,32453885830527166613062892896101777,71879662700903225407960857724844030527791423404554675431605295412760116296373030834453823129214910198262874073245369345483,39516451331672062561957119785320554424621874153764368262071051049259641731136745647525538165754579067847811881773160543227655519053268,71879662700903225407960857724844035998468455555642973885427438116821050823288834384705315209240295515674803961151893906929,3609584959049936754877075816723241489674576195793837050036125878592741015565444287749140590606177211397160003442550958846991910531999447074204517907749525607210974537731232793470463]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 437606363544960037157731044016743525650860795759825473298225600087876363457319954473530598653506023319185153377450263769689442638539791304864269412615947605436197393457865267835206138056264177426923447030472320557256744296355999065785789514886426376868123621245341132889856002467477896486705181929882295516835457966563799043178822109152955929892158145333975547152399584952932658337517863347185207042446266841055210600196372460450697057046404758646040726224965206328131289662462592311298174264352314628805398460257536858192472546166029520576311346809409046066419446140157064861186283523490953727159103858968823323867611148734545140254281436731207568399286096749730288583207168768628532815547656007868932186609879007957474618312979791605430358569943508445839894402917183906025052105670149295238388144124829230498004851186121318408835493583921179613070422473087590216903666972630403575771422298339266762726678832718452090778918297958776207419093626670871873402896539126969264653600102195631219468573514009774273411818980946703432823946775513181563813023923407023014211057194239274444710772286915818285687714400132331160026912883217499276070975181676886531971220831518593868027382672558477034099992970040807975906357234823343240954903221170500950243601834684053949150302757406987281678182330442806320444131592159481677253022979289347405251167942979714193712573586714078844139312602224429184270028683277932482744975895087731446329911679441146878426306049468998615151950956605290776637085967188942916769034281367103628317961578862555483269401090373749556184659085489063493180865961821993954406358934621070332405372084195096348479511955401944007278858996147684813856250876036719989579404564980504571861178267796524072669298751178617776403299635235948264264087199110472511193826241582076054427364135975402158434359350326995844378875863467532374417179955345238211930381626080275073080588885409107449878231910290113658972044505211635798050955406182941274403281635573757367078103442058165269875526314273988949614620830061295515998709311505393580127871496813193430631398988402587176530307023573976312332965786056072145218683485943458226418011717293615455661094401523733679139948420312649538965176050399093050274210344005620273425265787349096872662646975181296543330864686243754978334003719564323846538943458005052663125859562377984261016442126975872145629137148155136432021353671887134147907469270795894209285498947831203815039080089677868025182703568247502380707880683435901318039165599278282396102093167631872138734905864516106658314415493816148404448207443043487845355484114871935272132098568682660347687205670078246478767495192601671591931523990386091167267921843648353498645186889870131558453883782251956791317761822886026039545268979802375192374707447703888220403785694462716)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8774372888293850757807721890239749820287038989813803153272130346319742704638651491664167888476935848631266089214518890,336186998797245569003088708793369026342931076673187340289328636966744851511451981663481430829238133429771663665374827,373126379606365393264600308887253664285193332239248696540530162033225215672230616611682305443192741843027877406287468,382976881155464013067670068912289567736463267056865058207517235384286646115104919264535872006913970753229534403864173,405140509640935907624577028968620350501820620396501871958238150424174864611572100233456396775286735801183262648411758,410065760415485217526111908981138302227455587805310052791731687099705579833009251559883180057147350256284091147200111,412528385802759872476879348987397278090273071509714143208478455437470937443727827223096571698077657483834505396594288,419916261964583837329181669006174205678725522622926414458718760450767010275883554212736746620868579166485748144776817,434692014288231767033786309043728060855630424849350956959199370477359155940195008192017096466450422531788233641141874,454393017386429006639925829093799867758170294484583680293173517179482016825943613497724229593892880352191547636295283,464243518935527626442995589118835771209440229302200041960160590530543447268817916150577796157614109262393204633871988,298741697454233880581799963303074647969173186167,575864973458292547958542051812099140109717836545634706845803154363745240607038614577906705905590277359733400432044637421676154,173989520115618166283220560973019288190978620829648768170991669495369591788759438597615341146484956579369342812275166241722836604,4676909069105394925903251599885962684029,368880972378460000182699468181652743807,313862054662939795986257278021062068255519319680,362234183124696464034819830799213176449,109478809488669219427327286965893471781345343704714882217059971,8507030514278351935930443396,37970938950183015200887424464594565,9833251743373016965031367973716341791806109998480261654154,23082203481010228008540667728153538671266552267885495350976450265516615308,8478221242834213351014446773894507704653978938476410781561385137530816000846837756111828451862161,546034822866630625759878833567943523994932148353812660893624569370745873021503255524294076385576034792301365994840427147142836,1037271427280340825638599437303162616230253225285227137942323078958285706273394663882556298999372841319692505294551,300185818458267180075203078550096993170108402810696510937377640985239916376302280034343624268331307615126285753992395136486877653098407713,38272860235524440420280212244017886732210256919699507376382222439741003086448114446847051066516085808030023842705769197901151637448506,6183144360606871555502117058680570558887027125262962514367152508291991630260050,38272860235524440420280212244017883451067118402756122360691261070449862398536442703555579517274279452471064364005510447124155073668955,7454838322521278418167822917304753186125367640339534454382137324971939,908368939305986477824219035950902507252092736020338773506533369773,783918004222370699629392277040250117336921314078344215096883601584160094924517789221827261551051454375778403386516126055760803126680723126001942523020219424333473722,2568159662857411038748007894157803591645265093142567788211064546080855042039671460755474862356024029582620189048152569723951304952191983396802,38268561107941108391887982936611244498194960475685230090604058140643916759977177418458637835654860632017855062045289535264740796901357,313496052594897734124073417032530446697413799878310707357876518039812040634231445433311497203398606252955809839296580716918163174968109038,1411863078195702263476385257509564280414025859458628075234078699873221105032148965764484215513214942981048671145934011586197706187280366495680010247055359]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 64087829466866115158735633205431635387024063969613200065361023468108451658841254287251772786474050896656935334513548432554772460346908898160501371000448925310678032432875663736118911306302376961632595705194819216323808670152532808735253065220314571474045201059994195588392437562342186634990539834946276114964095521936057967625907764799627871865101732751964800318906093257300439520936823321700790711398140204640787133713510776268200746891459713224508658550339294201351435826332988220307125235970683240259749355516860415484103905757967900701695941988776999872919777926246705956158219469235888428888775211520317223372034187826194928410451792414482048450792909718453017806609950782223959925864596926022258033290735055858455022549415825527410440591991089448042039606261852845801816403881396988279937111717596133358160622194028605674468236531233797240375098213106458256673204805018661514076632154737283412916105945272183681373082329478905542601899176119143787729150936028638481344422871608657659694134524654123020925562365358335314163771247902443034658629844730966882768676191502853757517718006498199291281723812818954946730749865744434983776096251788348201948684113836481616114443667120239824135881037624817419048024730833516476257275026065872699788290811247462055294055648000687424184482742554151614017715572044935629902783252359217989471542616626721127311169746994778106854381470880776924976471820520603407029705426962578684974887558058932662464720247195538773352811247457644133794335467754285998269809111874501103395566251356869956689399383684070012800835056882415972809336840024493049041000151556602286372114459666111508617887429730021417917258325185738880712621459592828385995070165862575470364163232634734702337778222947621837977688463281940353417222823492029747563830315768426185599823473210748702263457972907138814237536803954386096033091440262763441058020431899835544246640202117712763295976991551907143548047606062524819507874852702023047261466837608415569628261775908545979124373514869367718525550717426019510192121670822610999284128572899568146768701605915910276846039067488311432670754018054358221661896663572479417810034517485831006085904410444333413461291281691116946466517282971572364947842911006533157760932413633197494432719395264106137299843100422831085732240636529116587778799676614119031432503269712151382923721166803642891017416374327226456624972236721486014232980915046936146435472038645534259763237404849206898811465875180871076690750640440859860959802394094488222778671731414472873846588462801953417190821559477889930241137581389789863013527671946924720656007342308539918940027250055459083482190894436934460559321142145043246948054111147598158097629075199314579536690352942503212453155519948015755150436136814141367059967231057941095700487397221359374320994214980970483506165376287273304619215504297224)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [38268561107775602310067555790103814294117895492957850019271131046736031053134322813615368067333498156159307436375706810641049802876982,9634907500486095264242119660621183143820142655,2568159662868509163080469350125560800376795658010190555489132146339067223242275204096350775966591544415773231974780703478694020287421252479066,126620047274611443201073129978223576648503615793461739395975993457454724691267866984333671889358299214899161179,570249054065781606458656950190445291961804263728531167682783109293780686355653176150970365511252051697396105283100886903662691,11676239042864283797030034108342059080585190292164466350887912449897160727751209878125793088280906460719263763038643876617087665005766757,95651750355598372352530408817345087600911245158843343914085255283414241755245726775434399304585814796096608525411184122389835728881608403049,70296017267858123813952854625185520307896627684431863382482924609760785325859853429090639713760570946831649796218517825653,2592645888439521914562379472110291770144543606347679960436619743608498723890439855606373518629207361889579292400067651702,11676244604451105861551533484606509173626846677285489765023963549827339763959814832882929969087530579002129727897783979558751867840342142,1050918240397635589228058185174551841745027,996467079677526580929101913581822694664339,70296017267857977030041431260608777215359328350867652402323617839572706690943298892156701631257614890141052140535077251221,575864973458290593787584008561779166427034898626937882207289792274602573837081477570885682287042756698085771354942907695081624,271182389694265044307278292403639560345,8663554745866520402525054423206462624849587948060342669686289960943597036779476766023102939697812950204777672015456410,24264261688259540555835033661610723506773567651,173989520115618166283440754762760781043575138195363484790424132152196126375493454601887081888891058668320730066902457820437915841,1425322148787144018192142835490974008860496861836482708847717057795676225094865379810914667829839298635594330890292331007875947276501,375712567137993412684882498470465788558977768825685764152190918405262875969269449417238854746883506193317088254862913698900584665,20251759279686958130449629493872028379538087189653072090,362234832399535420818180432880251021531,1400966981459696619923146606018695069179750586423290076,85173503734404319591270983127033513361586549203480103289006306,7346998535852675909876815303982484091002699895926615913817284648216804,8663554745866491285023187089958095906460252223115619076286985565843849656410662604383991539524021283063629859914885349,126620047274611209577491076128683314693004503498699204725168860698558011733592011429051164631798140453420902630,11676239042864283797030034108342059080585190292164466350932376612164371024987755355622962996454259168980398698097963356958101534725482727,11676239042864283797030034108342059080585190292164466350880498135584729380123539052792643913121166388995462476812097390469684422489778408,1425322148787144018192142835490974008860496861836482708856764529623022731128762946756857306171509820995637759064990857055994961307881,173989520115618166283220560973019288190978620829648768170991763863415672788814629539497406377485842731100495525216226944680569066,1425322148787144018192142835490974008860496861836482708856764308713218094187928247275375160179551540195536382778752719728608997910764,1425322148787144018192142835490974008860496861836482708856764529623021084820270724776896783218405279978297781076203629891591379986669,11676239042864283797030034108342059080585190292164466350932376612164371026634264249221830907531442077845462429707275599462795643596155118,1425322148787144018192142835490974008860496861836482708847717057728294463195920190986981270766052182808345352967938475762843249649903,11676239042864283797030034108342059080585190292164466350880498137462408841603962158500295424185024130927494549666781360994007460635322609,1425322148787144018192142835490974008860496861836482708847717057795704203493693432474901673089438074305788815844098112464682148276466,11676239042864283797030034108342059080585190292164466350976840774431473498895489969888357669369977196887349812157890358107392811366197491,173989520115618166283220560973019288190978620829648768171875295235591533556189402200755243227334128400415218747560997258551994612,95651750239144212865270039415538147988153878873411308346716612401086198527369038856860048341968748310000477495719781515046426063031477840117,1425322148787144018192142835490974008860496861836482708861286884991878966048318453493097873189301283254221799281269320683564700903670,173989520115618166283220560973019288190978620829648771790598980239549480325807197046936552115549900517054330370942595907767609592,173989520115618166283220560973019288190978620829648768170991669495372404028443547036490788986479699149606900733388011118484629753,1425322148787144018192142835490974008860496861836482723687198540281944019419035725755701135622241383059160955793452226937356539767034,8151566181430924388969851131,70981927391724958908080208155248820337015455785652125878078568501341894850458076871414139260725607558306811576273778878716,11676239042864283797030034108342059080585190292164466350917555224741590121505730225961497294247192696531141438871175901630688090371762429,173989520115618166283220560973019288190978620829648769981347518498389736169340957272114472716460727257094616946309807906532468990,173989520115618166283220560973019288190978620829648768171875227842306883908802901781062234599440693331360705330025862535651109119,8748303088741488463325714794176457609624478443844716833762271001362092370026648538311439175474155317324623815026780416,547204605563699885962787461979285761,7989550346296547512709916930,24309178991265429505331058824830807132926224643,68934283933710345297884575553431846930568849423032715743116542095625803703559845830908983929673588738025914492293132429572,69378108131506532711731960234334449654280914356064699031551239772046379976454293740670735457309955675481330789150888143109,1425322148787144018192142835490974008860496861836482708847717057755214913133159733375618427839196160479989144489615031139467840825606,1425322148787144018192142835490974008860496861836482738508586514798124776881568080650837828367710580616332087587569053225206975408391,45037030519722021086412559163737615726248910928791264623745770899725730174295777069510381391797353915897084522719968535619849,45037030519722021086412559163737615726248910928791264623745770899725730174295777069510381391797353915897084522719968535619850,45037030523418665073701103000552385193166131103707043686139896962591574165267343541994002849636840279974086805052227682674956,44706502539023540774225145346535999673251928762224903076497572564954371269649187869081408244416982637550291199039716003522830,45284926511715008298308071241064674333101782859818649143371640260819476336980960296678448803551733511791933509561611442039056,659893331653958006471756153374193219056574521294646499703148882193,8153984328218058826672089362,69378108131506532711733600672378036913224193732735037247575254649119549887973865524621897299364882456498172953517554247955,21238955092238545817361622248204185939273920208569844020715500696513799159837449264253802154368412638677174484677929040193812,1425322148787144018192142835490974008860496861836482708847717057795704204297088894818435248195217919737897646140711619501612716894486,70981927391875320677344517243550025754911460605490748678768441212754946493103630643116962524691218130737785116998217345303,4655886023174566018863171323824553699898910188761665030880039648737124953070611375691644022618841883577034556666876101397485562136,173989520115618166283220560973019288190978620829648769981347585890028077741227529595732324566590166176869794777912737794801903897,1425322148787144018192142835490974008860496861836482708847717057566495285659611700779986664766590905739621744418002459525182696565018,10875190042583587910064891544333865308711349831940590474572092778779,70981927391724977256069136075869806066571886416022758253316809356767839867379453757730353024822193024678765644985573419292,2447661063330052499917770501199983807378297463875869,1425322148787144018192142835490974008860496861836482738508585962631457086968971167073086325753779124973518115963545955565603383257374,4763516511799235600292301088843053555582850541815236306341650995334110867597914316984676085858306110518707919696168366027086866719,24760472895069668078718535901631511317257363152949739427404708180102643885461061931497810904786194959344442690708579949508854330073131296,1425322148787144018192142835490974008860496861836482708847717057553036705090509621658911532046663287511406196227656665651400446945569,699390463324191176570644913402443529532798872589248918884356827426,3066746671217807464951907596237061912398766804873417376056060499321846885205366362042840826032952180259708046804230857651494246787364,300704195707453404433353687552607483337723980069,11676239042864283797030034108342059080585190292164466350880498137462381873429169619487873425041762962725440451632733666130958492968790310,1425322149365598275022918244874627936471676373569621312051678663973992759649085580248876282932781359997369440494842953550290023983400,7454838322521278418164168850984653613289392691697964104118129689471274,13364121469896076758275439297915552299741827518522165405995,11676239047602981068990209488773891652708293564914065442536289671670501720722507370546631294291897688954223495726961345793302716454381868,783580255519185155615666821761468851998184818000601804236965445376223377006035099771576557355931586004180410332494887255451302840308491425524013,173989520115618166283220560973019288190978620829648768170991669495369993621350217960601113571942251607639761114622915759682201902,70981927391724830472157712711293062974034587082458547273157502586775920661693732994666283361794476543491366596941633923375,2497274244606488543072576429647015155041632352577840,173989520115618166283220560973019288190978620829648769981347585906483926832462663608238853612572086292595340306773637165639379249,1425322148787144018192142835490974008860496861836482708864000762083418060104059673377484027731634312665858127267166283284007897639218,173989520115618166283220560973019288190978620829648768170991682981929363261509059538097707998346714718035934112944405114360277299,109484816913102359272953596337067110468334485536313959277242677,2592645885283025596789132874645096669880225307327065780784803597246940305866801303840138250205302960262475590318380132662,173989520115618166283220560973019288190978620829648771790598980239549480325831142289762581628961749689353553951936638706551728439,1327335557445981228814984333363903009099803376649022102959139128,1425322148787144018192142835490974008860496861836482708856764529555614635732356769615351494073434250149591123605025216445815938197817,173989520115618166283220560973019288190978620829648768171875093027762801592939791881815693342537041031385789158389780352650553659,15355893372893482706872657584469586762229534241381430506170167655126859180598289225840545212618728394909430642108148816876679510962055484,21238955092238545688869697384401768578000319925494234616863689360830473940938673572024005654530863215995153456728163064326461,70981927391724977287426383319550898796299926409408658970639462855132658626722234383244087646725132268304242737244727781694,173989520115618166283220560973019288190978620829648768169887336156701570676272151960055567405015918234021559022417758262009112895,173989520115618166283220560973019288190978620829648769981347585906483926832546474150427036178324163874869352625908909982301137216,4671455213351529962434156721715778242733477042097670688619590775635253587071065270361094780670123756968080397114015976054130321729,69600020230404626418657703038903241499155495949863078048550477729929985096830795076102436394264036561726143270481184270658,9833251743374712072120926198785231069084212835442521647427,313496052594897734124073417032530446697413799878310707357876518039812040634231445433311497203398606252955809839296580716918163174968109380,1425322148787144018192142835490974008860496861836482738508585962631458733277463389053046848706883665990858093952333182730006964578629,11676239042864283797030034108342059080585190292164466472445521394517925481840166336833434337307046298756330450420904205460265869603088711,44706502539023390027125710087719696819597143782427815196008868148155918332705434789103417385962830808419189830740578119297352,1425322148787144018192142835490974008860496861836482708864000762083424643126576196006213861378623382676235874893129889065796938869065,173989520115618166283220560973019288190978620829648768169887336156701771543527684333840010150277460879346874297791981111113525578,11676239042864283797030034108342059080585190292164466350954615026230076960653062013753545870717693617118719034209542821359119456230549835,300704195707453404433353687552607483337723980109,109478809488669219427300061053307538050747698399887525885618510,19870819354360416630346763870360472010294327865519522264837872566914033455234516403109976840524640499901449632105540281128223558964135531504576869,61070035538094312801615837734783396733989923568748039413789809489490323814,300704239263596370313477010864701349792130902375,4912437461100192498391180552552,8497327532225465515135057059639926462722365008311005156496880261223485626367302210962368356782091807395836628836657513,1425322148787144018192142835490974008860496861836482708847717057795681161608537343429041088135896573625862996026157538545563628317034,45037030519723073306879356987110628947110059911100314909916020218378488625448223437222180330914978664335280528943220550379884,173989520256847273226240276615980013237547909625263268887177784466910479688771010475753082252850806153811010996983043252258187633,173989520115618166283220560973019288190978620829648768171322966806575712106850863564057826799701595815085831198891793185490708850,69610107143991160283903005651166462915796930880018022281966214803613701612497286110019284267864403320541043036831111817591,8497327532225483434734166787510702439481759769182635765347002474524941290344691010204708607220041056301529457146046840,2967419107278430314271948121839390065535353,173989520115618166283220560973019288190978620829648768171875227845597893023493206543321311260189698165151354008937230880833907070,570245997723573480696492728443500612588493458821741491843329803034351850802066175496165228298010851423778537860463681769417141,1425322148787144018192142835490974008860496861836482723687198871606208585367240360016310458696693457360618541213930350040447438662070,8497327532225501354879354934717451872878514845727602082655518423294460071907041512248081585351928218014895567638997432,8497327532225501354879421773953843603495608330663031721372957486755767717986714590859817119573760499137042230162860473,362234426305629319069331621562286909882,1425322148787144018192142835490974008860496861836482723687197435854224140878926273969081429012212651580876087798616511232598540921276,38268561107775602310067556010297603761670390359273459140763960912854342809013517149237327359996420268812649880771642574325004441332178,1425322148787144018192142835490974008860496861836482708864000762083432869644928429694163530855429045100063855193591465270299169237462,570245997723573480696492731724643763328647469867370413851200951823766480412598638048796764557090926690455882725258430915914205,581550966654266414756483836413741831837201173289304911753231266971939035586200595311592631289617325432696829051573303821576670,265863530837507263562868427665936132575,38633434304443427880130318123545706419067071258404938277224854174246648829963310478753280038594011597136982026722,313496052594897734124073417032530446697413799878310707357869105535965899725952429027512383004949773203838607271836264300250123044571425257,1425322148787144018192142835490974008860496861836482708856764308713218094187928247275375160179550875581538490320816267825078857738730,38645644186176033130970220119147273677785250935208961073494315386276087161803943804017236576475549155330924574028362743775465622841841,2568159662857416453540049967043551163356397046523810454328442813766479662478717636292958709492920908625816773304641371366974707375023082023410,2559972551466951414446214439665425838917531254356177304105940120598302609152108864329564049160610127683645207549911300390344367488322704091636,38268691077163548289479649974231926156580356563902949722901004506593495760015392161159876249351150863712162056340528487735718899198462,2787763976304330133554246848003555584748031]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 174233408059064387738681371710528254925014563512020911360211375718980568488790411955062941408614674008330209091032877655307889583036204112811708174616996594114748147643090729923125825987359809297082895094392007490753867532323316151286503566209706799397875629962589627835020688567511003912929528794985200161587285695990781610928207133279132218538754293747363617444508457543068996515255683350049760181825478874686788784974282087594668317950485588534731207842135258697010579576332258205403011881838208222609700946790686238960039808929869408605445197210162096349069282307236223070647561062792122033846159736353133755552384261831892664639739493295375521563359343998911307884625509077086657527640286077269639117964742227484942342457679586606761663782721042287935336060018693591341830794457110256111255067781080808333035136566824651476991069155465541698293122874097731180799100840062033384606252242766956765777970176559466471973804572799694346475614589925835109796837369545507997254783185051135556424324549788633931050783720781746217236044934007023551005360457528120887252144622953364446303768571963099567180420682376406635832725912434630115167830166723334261662066872447335887631446438630133508571305790275292014630721195671649572588844744090269762815111996870527626500493191608444711718965484812696215351482691875654781620056673614939584538594012051117152859773967770204863219888537029037807097804529524912957057062675650445457986822147731965158431089290348175422673378761781745621709426523780102209313356784500294952622271622807212923353716312329306292668190293290857798264472920027696551403652869519545557790539668333059205686449780214818805779066109219092324232471964803080046530259990016086013261574141874959775559411957654038286677108507925743962806176247551352836490602186218663708881539105942730345778278203554113186029206382917616512804569383597664260958881095212465750984658624407421019836135317034835803201791648217764063490789533626000427580739164386469267258670472985211585279162270523781331036787486006184065041361912082153175877374023968844350142013843375392825220128714890003894261947538350078241316155375838970342912799939968913127897596125184473004048494111578808862555926503978763509488607018871668221676905043608812845618102744260775943681879656463271969420499006972283954759205108287775769698493623900606807031402512123703834621958016146540321707583611356960355619841088616628319288823354650501651944995069430624819037107420185455840147877094336231184654571186038220175009267743947970311859819584771107438749238589875167230521552394352040392821095894294909115175674097085567656790127847320911243387557953157464539890316504609806705619613932352823678413933410284643965104235163838506598839565123641119226556572613526824410644514678854242033052926440780668007538862971632044679162872025063217505354310069011809115223356261354523631558823989390635244722336503277681870413148814424654595442470494830726674298288843474275364587931409457001774989208253936140957557743280592436590133481509582139336804125389373860801720719651357678169428203375119856610270248907532950106397454338662533266549072731162686418492684796072483446809583361689882433270375749799050552698636828910095180923601070246805064036645533064878110109870587913858730441126296101690790007279674668942343783550668221667987405326298381766329579780050405914464799703689147116143562034944205963280839359301947638337319475781826322413466917185545496235282403416426132032357)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [143573257111492888054181585656402389508,1425322827691866094806383929313373585197989262736291244944989255842124849949859282301924226615816216616689290735611244289935118805515,11676239042864283797030034108342059080585190292164466350976840774431473498895490190567715554057972800489321721802412799205826405804911116,2543514696838579109320149287317045071901351685199519321562323962106730689657239783282605031910500040197249902177193841179519026619838896384668,1057684739240662809027657722777287907034009637736371304615304916363271298776602437876489698039768809588416430844581,2568159662862963825427590447798426073580591883929295803894197915480190183523397768741856590358894398006233260779770406182695940782833671449260,39593719909542588390183142310390509,2964504570595189826518773020590265567387632613461067679522984488748853474634083101,32453905642401136733859847690496804,2543514696838579109320149287317045071903592797307152164584696955467519541536552804609395888714084388185276290489302095582496440515499059686284,13862225242243117710861571482668886366230267033735358711062968338518998248175594007182525494706136686540230232369939604802031980341339924154982443923,313496052594898808440918932392310008745759899065254856959358465097760625248983131572818356371040967439158420975544149788292205642273368983,300185818456236250875087237291948623375803361634984416038177037571807773252578763420303975949166642751658053369943863949924503159067225020,10000653009450067488450919322270288235181426378082488395886093163433945037559470929337935381005020802757438401,34321207321947453941843344836149279626798251167141559562706419570572500636197984274717140183566470765039819411366885177136740966745174547795172665478827108845668685306566650822,168823867961053323207937272266475550878243452201927,4476672895275012012831032847304,6296756573334160830890213092115521161228558252572647340343601814722444366053887151035324663804762185625702413244826652850313871011810570921621968803877749036209355729875,27420280038495982856943039928118428154980951062577296664841871602163172625422036057536111230238173900283557648447252123212203626169312060695221827533375459014203060429503246843630431231]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 391161781700046647863283901491795193430564855902146721439274891310169595750758128105309024971839958291609295627035318856399160885922898334904794587183601103517278723750628941702912692821729702637620681580747674210116325153448489897390550644046535772120833889786789529271065321790478965865616244669014509513025470290722006225380989670064854626111837421302137695978991405463721094587505528984171353937919338219958509473192636186711508560211568895003642053351095932465257778813450676362752701416611037111158495103626668642016755899935531771140719876065252621600183828800168740279852410203516164095776717173012656203870224691768089079788904353165734514313997040787271419219096080881756025719127490129012752165951990270507152115150734707254445394718993766238156008692521130659249550142598670277382464177934591734915231317142140853793783150549738010608093597349360584697289462785774438884331058586533293148408941840506040380055156000436719708776153762245404504716511154992942109479383678591518647926547876181392109696980323776870138428529116090320457585115841328066453502742924314817174124418431271398555563265181747875210943033775652145507441237855954820275017182582931134937890366334629616719126468332302127093534857172843075447031528091935576202952228687720281338541170802702311238759788370608286198739725195292521240594197198031283738554121015237716492147805129620777998072949543926341020737546073949169244613799000109702935998666596736162498187098201194974145109854816657334002771748031926678745817564095729264553701046048995249558639098147603269982128337844970808237001061758379690065947547737177739876137502949246141216341849840433307743797269671560174095724666042101174467573629809656628075059164799752685716700041947627673359270817136963314291985633824285155038844658204072589646847793356121085938813041191146317243477419199237351525385809091490553034145355260406625983001311114863850555676610120401035803762483632853145320659274280893204080493021670891145526294075377505222225355133939442112601251541385855238520195979912036082551149244432264627723421069199142917326526140013784114697594268462425989965368684869064988144645423986427607542060510682088035106807397284657420030550112768295462227565022823015515692965590638238771280689831328108823008704354945399067597629942830403351153325773086478939283314922193266948582101033432776596795154982094167844894517890385546765624853409519857404964167647398388168451712283084859540154098522963206254948526322702985320796697211246109965149621657349395663436500011679576785151217502024818536010929567253911445905068865213210376628025961001223940732138436529247457876677500072053641624701093700960703764070363232301519107103046118651853739761387698328076865209993384983931878273054118800467741062745079824729914076832454551955014570945444965208556165422137507284966110752889049579235525613654246236860965033211593241)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [21238955118098517566610408960655446702212820446570120508482520512854332936865607941420589577208301268319876226925592584498309,39027209161079522899725464600781463076396947928656733477126638837019307126964363365629137208213046844167154284990017781561956306627721,4626626281312526970068846435091554798239215752193806792977584475552190132523505142545187028088140658226317110833183606696409410698,21248031043271814820617572752749500054270389267353180061809535294069213229273723692436078570195929341988187447325404451789581545738357215680638163,4718029397331204838839600310671556666662023824080767602461918173904824442383735805723488703362132950233499484673729088818436484528,173989520115618166283220560973019288190978620829648768169887336156698757946150559058949538968304309274212408180922590564307807666,1425322148787144018192142835490974008860496861836482708856763866987965340423489831828434379952320704004161372430298107151525538278836,4626626281312526970068846435091554798243292310762657814083332143840249622949808581613272887328000141444910339230195342775653871039,6358278743410982756056146197329889756132839655788444641317612958719313421579263187206686190821977293022039313950993581452615222438480376074004351168364572078693100400127]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 38187223593539860615139683513589454876419360402776789963227432761024970150869199594740029175701232522111551940472248562943250350516888702696183342039217024976332326739890984530092465698404301229278268817823727376593579209018589639823366571494206705476624778795902914477717225900751877650986293633702515623573370258443629884631139211137154869830400408030091344592166775892297736090912262470004477823099557215686917538979553052909596701391523263059325765960351660324166339744406414501787812035203267421397531527729484513763972375962178160609821715195419474505221750609333337012276346351520780650161783623804548813936064736357264141044906025752391897095855940946594009106805702693415602684550895605984148938460756265456469463188720610777061543678752966415773548586692535454668462680823929115011017235412742790929246842835423899341985625910318126974884264465955146191871144728250900626301094715280517334170384484354850084005552176804446575918749143301439508790271219259165173008078347030343519592290633369151237653391215862901965974589659956391438233670131638905583998538993416576818010273793837642323232287264905871726040596643235582665521936326352593716774662302765107367741521044718271052902441373054034668933994640139048760517873228521266649494969764311027872852067816569804022686939249576587222983468924741663558059852596017975637956436037289908647629874649423309815290813920473566733384138258251989035329210164949815166528652161925152865271044942255863503272730090150869495333791217994554318938221583373149967953451728651854030143473763101009596414404741912562165061661303416634131829991896638177482885176369395603754556656022716624283805343645537202536001059078258872138629946391543825814272086269489572367165550834339014224077116960715426264397855495990918840229906188413760582559984817689355147149277777518120070173919656623599436876843368073865691220967810351449844578148507594556953934078563710793194965186649620258845178719466685488472217285988992782391477016726754725662494437646628652724284756742825238412598975727840809693319001798227394957625423466803439953571864191359389186109360622720108370594616194170734421211432176146837538847343490632643293132142659936910824695316463497433796270796750491898570043949890628661805187570207967322929617050767490140840214870087410569544465741284428976539689603921899832245553182905793272720871527147445810546313746117619309692917167582387363152036924119256190937611868200873435048066489256968335297264589761564763007558155960069691446383946904206436852056545851112564901264199508707216585664029307139811324128436197319905230414797926809225275480808364478546297682963336860215355588793435196275467529695239009707612267451070954092136343551402839848051233720240494926584147873695228834437571432229852075113862647047041201991189969)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [564773715980533077400982230846137060331934848817965654527500735074468238861546210407249226452110448167612312883997979539779090,173989520115618166283220560973019288190978620829648768171875106514318957209845644033039988835897684532859462123304795123394653715,271182714410914497495021633079165595302,546034822866630625759878835755561404150275893712694887472631694756812589757204099062523732399050495985480677597182396064706307,546034822866630625759878833294537183397055657807240835805198019027695189455896646514488951452935669095199707054668852834185016,1425322148787144018192142835490974008860496861836482708864000762083432869042326663097042177527193260472127879247765342601751856000826,546034822866630625759878833294537183397055657807240835805198019027695189446917180454727883923492229482990864181902803290140521,2518209079813503259818784029621616306033295307552446709399654713522794787206234055525326239509649592802889663942950805896266992270879223820141,546034822866630625759878833294537183397055657807240835805198019031310898204036563176180152153979392930930210747857002968494003,546034822866630625759878833294537183397055657807240835805198019027695189419976589978365412524556431419634549907481633740664775,546034822866632730109119524137622050075056872035503416663408070292487664247386042072899999364868397511113873908712078202482640,32453588691065453448841339924099026,6298376601670202698547318768816294188321831471854378704588885410839995189096789615930008314008192808894659696030888814548292475178486184645851053490908724844938928435184,52094527756254469489255605919393647486234685668046370936592071629364896654642120034436198793080886993731343382689664426376802300549416263942114465270274382763076834547576831]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 521693684961006425210948359973882808417048186076558431733902639868409615807312789873822503096293068672999108961619371235353456784783669963521940010604261284120385017608224509397464603231702424577649790668644958912874788838060451360798121297401400016725374894440088800408089178235378835424852064442238189909944253754612660255597426126937376974133067733787252810682790485198756339688791992190264913869312420758091864652207792886458645154690039417875122603151734530514963753739096642293979958413735167196639153990569311476053448874849841118841916354746315633364860369450001271627552982041456070551886274143925773072918700934255096403633430627284599976617444273183487438272866638158502816941771228723168725031898410937131213928830444305669366452389954471998784454125312705747356074929086183814976400898060718229873279687852652369012665885057283169515365708804607211165729772100636888838369262279558174447825691874313706060737929788958041926855535325861034035365878077393543962262500230837055481720655579117921093996181414300199034943660676395489143366426736097641403287238028041488432794670230050257524691621897711045447043656593099268115629644179690393787339234650193188328939889197382219886164769210116253347190667585915977154514953458384020882020680850818330751231631441365685729278221888046600367402982847731607141372683660288289830101201541564174393875091694512469628155278497487172009070461701388385586096282674896731829758342142324451938297943200255881050344500711389408541431835896590494657191316191361274506859712040783132989597698524786861249189569137596341711765650432863791325071665589855637888542228216995671443489073046175217086496978649211711662663103799011145292334294137181178324756865717191950021409554615152413561243248425091767985976198764080249094544336393188555645059907614664249072163163419349982210881304047825142139270108225701609637137445431415362391706334620121526318137543493678137991271730071255532046225702438142870379807164787186224893161026006520077380190586920323330098325154288420003483077405919250924297261541175907527346532610111426484429264268304795883546215992343045761711354648650334472045231356793465358794768150095456552720449319146369478861234247782293005922119991450981111518356528302895982404176000115056963379850670553889097879198101362250165802518535482927858445029726150500034942364197520572547227100825762205579556289228827090947306099820281811405598099995711658263554885200736540979507790705726836659095910647549338061661071651051255394939116972682313080972339628706853915590398099569555410333737460831327222321006516310382344346925133776234475279746443342386146416540605798585609593937763317144511847260658554982222545442568898202867262559665711173179411367939917765512348264612662152867635191728740205123110304418061521553648338503084789228399105478713203256940350023641833314835317042680208784024552884)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [66654641463211746308578959142399558520148395728422953589501711307091697927243236081343433983666086557520011621775708368949,66654641463211746308578958775244186188327409339376793479862006514071855364708053187733307768524528782763794965913927791036,66654641463211746308578958775244186188327409339376793479862004505301211346888732112278228688894043633415580667553589080562,4473117268923438086224927400109103864219024876872835621182538306264190145634275928926968220532666413638681356486940233823116440053,259375395708655914074838548574583506366998785837882342230713229130318407834771697686465841285691995686320840375954244749540638726791595550509551738513199717711267692978202403254783]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 5752026837543265841398048136149112594008689298608337524933441611307474517682419780552977462496479138998659471705611652042707668282749340499773481169719107390840120038488623083607963136824795811350106291145972287037865785277151481434832206532303640668256099530507382488849806588655584044602493090652466171175658040219263913235651971607099983868605043025121231017214050922869075967876918084270752436271931304217600944081431761328795181828562128554947276967837964075346801864401969042526964447702503413905013388721474982610630004658154671679741673449258356479062312172743352341063780185379150781928959152238326440242399608776085614749519519995673484782624433220600824112655677826480138229682431824120047866152183516907705312063467735586945750160408248880429687188253178438107332153403985076060993993073701623846441827447487693496845721575802437102038189515179612067072622512742753341685351167988502220912928119761680521706042432994010041757555369416009215381538261850246489016943434145817263138149815324515787961812295673742154254054408910359447444754445584127846018964359343150828220213156131569970897040055708689294095180845333446286989567671949945159430485617818153320174897662883414358777030991999184516712974035606308880294523454202261108868977585195865813957377383599580358956671050149826651955779176732420742827897500210880226948477563265932413952002982840984591585831138003394364718203168250000544037229087031761168251430309668080924116329648313002940103845676096303043973552770671777215706770191564795549077755177168841710698561934980077604861581994512396842240678058005471360698464225260735201701748671532991493445876999985379687612630870484425053303080379915271096466911414658214444248840470623140045999509311993535578293300517563128060377104070750106536822681671330761938025643130766867044900680012842896205832282265959928870162503652701151029293091038570243648463299020543726875224420883779619972753583152925430955858046922501997462472147171870489887410884837219435057010386068200016531614868273065766971176961562398456344026844147176625357963458707499220182829234232360687955468724114587808226611788456669703230233324699444664198260494831570622252349751105389400831666099736371983230693429124832047178609996541092340316968661111174258001892056708506570108868754319059692376100935560783349082892985853812047143426452871369640935303028009976955120481852321236031028443547773181735135127766160417798627298924584556939337838056305386391634737708630529604314073806096806534412299244057290702983449593214760751671593425726281617630277816181475288001483123845218992872823257685975216738130321980917726325396438100820822186129713261697164316884300745262656783051266549018847339475821169294243753157666495937745034581927742193437978973808884089525140194288)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [8136552912989715125558954928618675071817310710373143735334717346838515083462540394891899453475986276695708798621430492,8244908430029799943392722288894070009781279993366923713671575153700190818334157724073288685676919794707927025594774237,18198584230134182473617293336660311010106421983,69610107143990903405333585015075758372618830422575865703531470096966805602952070050968130905770091118005846346804018393957,2967419107278430314271948193896984103465830,69610107143991288719825501095122220278777799583211600886887280717762825028736288261502003973162213226175457722212408210368,69610107143990903405333585415605928140704036849044239972070428689424619187702398385306920389134677525228143768181424632775,69610107143990903405333585015075758372618830422575865703531470096966817575573483065724836830356240729796343368203410453471,69610107143990903405333585015079840401864713594769911825641675907162800688318680912727712956177517603161353924989465768928,570245997723574382591931042091342454628342816690684028750742856047303774194762347669722646693346426811727747251579977304486887,69618121759216069480114709449848429324591931752526425215489117944416651820280885417790967722183075006872546370367801897962,11567308677731772106337790265959644685500610482687821573500993780461914455860419294360766849973437768860391707192032624648738122255118676157810685492334801919]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1774180136527281514669981402333540432780015621760599277825614064948931690197772283805569754131825140579269666326800205482801325461009945156547463178763874985564768154783026239457833409320069212718388087903491657382016950018491167148464576285009940125793593980199482972631227119181439606095745797272308639160704206738344758786174785868711187350039592787130001364982486360207302109593725866092003612001942978412690492477209415082391346459180634568926262345527152812437656935551527149756496768905132503288454577098994440282161347891065390387876572794952669724746667243601108637125416121274284904868963907833239758564292747748787493905610067820473730498722946562637368847242927541171314741619360019866599910176275087081432946717948589844029733991483428974047201095575457893585098607017543520178870290055261642933612736879513193717184652476809837988528553198340937892214518455795644160989558158639883710752422789066078507939460485517861947874360957454150550000849919357108055129669515028670232381483339705678463478402967960219898436670793552165688151173138931817135098608288060084584522352387424943072009211968651455225297417653146534412580408047000781721386420236753646499194746490323079294860819862596041718322588496184789186442170199487873189857194942359534296021467183022117096660080802068909179360473748380088332485390233111313583973180570160422199149589903596906560872819223835274292938038196527898706216637329072780651135615521513549926605317918955684810279338484299882581693947697780720479188706132695067978538630010679072455222508381257905066083460847108763583831351800157042978015743077539542459605953456188698031462464283606378673330908795551128902033310362241548301399652238948649114546530760266593695807983486636782225160753952682326823108218637932564362454952483949139567815800947876406025724389812925842305212962652201542231327474798894372652209828528073036567510489704521073423534933977984773578662659258335129544745164961586224146680560468172988346716739054689175656572990873299773883819598881178391344376755190747063530435052827365704249112318815739982757106249692995621888115363248378579285591878938072273713101341205184720336388053130111307344261146934297516383246774924569081663972846698415347028522236014146367218816453761369427342619198957688740241998196403330406028861241697828198025085666307391193383808733343549174365661184375186656501561886518869595506908867286788741455755200071950797834987211436920011479059173139496350884015712121807740279875508491845313560532707000838526764187972751120176140710376997731761395462084089229567171217008539813591962919870220547524118720882058228480855149924177599174814615596272610196016543493914609168120612563511878449732850592867620609732063305905153769152425489182996106199878582831266169511643129983983285778937543977465284574059588396089)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [38633434255168223333147939018821068344551022028998403394758861773537648366403634853471842251196869140118623073656]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 377 s18 13312 (Replay.Compact.unpack 377 13312 4277162140910837836180042676093650330110046918138818704702092581829339777091914232263954533786727488365695770654725760353785321915141320526345278324323701619835832850735063694255571596557677609634687143506116249306523551650836334896758411423412965234560838195780301647956443580087154132308382990557243902987095497893570434495979168391644369414538025496516709639505684079889133353850135260903983544325765079186590355166981226449420928711241931316509577351192177191132973574966527394030006381236540074261301282594809104057174807332623019419743450712703344145092483716238895181733208515585642023367971953552723752307165093167488978565611880653843458101810487478850993692235791646602872023301102599407073334800160605337611742093950509520044705264721712427026037723859869307648054777560333538716876652295406025337767404791886645853282475075246528746329339927372294283899121565567923274430188071544862839398043498851581102386365767566437555536625656895224738709282866402576448744813394611562909563694414187535567517212358349484868648005417332921226764708780953225247940550577494963924290927632517706935538299423527333046249037330244437603355400064793931142829527571202906782174508509091078101073705313848858265311220259863918741060080347160798097112182094375347442000529338726244496161442148155486832755632255921330293980751550226225874132646803937890151450651082679095866434750653958206576837994634757753526230637018843341448581146283557991323873643685702416878083634540441465992952601001527348618577172179830863678761392052338749337037329318617128774133389425939882279024427027188168844251436455607921708410299808196661652688539614905376354294548090700787658877206533886298318080226052475397615452632288239540262995167370420519480506802860059753086218929656225037148209287298738335735420552565499748370499867429111365325889789387624291641108538811658541767938166005753818829963156499485614469987052378561693465189277222110140474964268054666215055835176728921104808437300115438982010083458264403028270647192764701243657018385088871430062677312846170859994841935822281110855226063597762906211368785817397645646630619008859722584579999952047873)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 235202681505938093380504814702532188404395629313588097414958810297313154564712 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13688
  rw [show get s19 13688 = 235202681505938093380504814702532188404395629313588097414958810297313154564712 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 235202681505938093380504814702532188404395629313588097414958810297313154564712)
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
    (b67 : f 67 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 235202681505938093380504814702532188404395629313588097414958810297313154564712 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (235202681505938093380504814702532188404395629313588097414958810297313154564712 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=45 ∨ z.val=53 ∨ z.val=57 ∨ z.val=58 ∨ z.val=64 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=135 ∨ z.val=153 ∨ z.val=155 ∨ z.val=157 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=257 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b22,b26,b28,b29,b32,b49,b51,b61,b64,b65,b67,b76,b77,b78,b86,b90,b102,b112,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H4 := by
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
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
