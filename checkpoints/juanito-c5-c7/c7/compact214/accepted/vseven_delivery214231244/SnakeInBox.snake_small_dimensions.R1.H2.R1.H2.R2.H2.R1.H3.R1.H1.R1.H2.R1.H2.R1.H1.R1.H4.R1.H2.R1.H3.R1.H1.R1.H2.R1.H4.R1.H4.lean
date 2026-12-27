import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 70926621139061)) (leaf 56728311)) (.fork (.fork (leaf 4489713) (leaf 137997233119291)) (leaf 451026428647))) (.fork (.fork (.fork (leaf 4243835) (leaf 112707257475149)) (leaf 45636067449)) (.fork (.fork (leaf 54352341) (leaf 861672761804897222335639683100)) (leaf 35737416622125)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 96214716899371)) (leaf 58384685)) (.fork (.fork (leaf 50993211) (leaf 688339999733990172990103502854)) (leaf 467402990357))) (.fork (.fork (.fork (leaf 4407723) (leaf 125909316427875)) (leaf 53823291506)) (.fork (.fork (leaf 55581291) (leaf 1049843277800734667185862017064)) (leaf 66526426882073))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64] (by decide)) (by decide +kernel))⟩,(monoC true 22 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(monoC false 22 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 87420906365063)) (leaf 57465681)) (.fork (.fork (leaf 5014111) (leaf 138005018534011)) (leaf 460154348287))) (.fork (.fork (.fork (leaf 4292987) (leaf 123709085556937)) (leaf 50064736314)) (.fork (.fork (leaf 54909465) (leaf 931005867666333557036501762104)) (leaf 53332555702301)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 100617059377319)) (leaf 41206341687)) (.fork (.fork (leaf 53582199) (leaf 792339658304644127970357018656)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4456865) (leaf 132505178579145)) (leaf 437334549187)) (.fork (.fork (leaf 56154801) (leaf 1188490447982663666200514658400)) (leaf 68726792233005))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩,(monoC true 26 9 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨⟨(monoC true 19 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 80823165411331)) (leaf 57088803)) (.fork (.fork (leaf 4538769) (leaf 138003676356763)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 4276531) (leaf 116008879808643)) (leaf 48185458718)) (.fork (.fork (leaf 54680061) (leaf 871577492225609516479488393248)) (leaf 48930482233353)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 97318390046765)) (leaf 58399683)) (.fork (.fork (leaf 52631811) (leaf 747768376060085868192602570766)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4424105) (leaf 130303738617901)) (leaf 405521064685)) (.fork (.fork (leaf 55827081) (leaf 1129071441495734758279226654792)) (leaf 67623924883483))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(monoC false 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,(incC false 14 29 7 (by decide +kernel))⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 96210421866511)) (leaf 57990033)) (.fork (.fork (leaf 47781555) (leaf 140202833862815)) (leaf 464449839883))) (.fork (.fork (.fork (leaf 4358465) (leaf 124805778268291)) (leaf 51809779796)) (.fork (.fork (leaf 55237185) (leaf 990414902064898750246514917392)) (leaf 61029808365607)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 107212249784323)) (leaf 42951385169)) (.fork (.fork (leaf 53975463) (leaf 827006209981051255601953849414)) (leaf 18143619768329))) (.fork (.fork (.fork (leaf 4473301) (leaf 133606032564323)) (leaf 442166977231)) (.fork (.fork (leaf 56482521) (leaf 1242968575382764907675556429942)) (leaf 69825498701855))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(monoC true 29 8 (by decide))⟩,⟨⟨(monoC false 5 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨⟨(monoC true 21 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 72018749857795)) (leaf 56908557)) (.fork (.fork (leaf 4522395) (leaf 138001394393243)) (leaf 452637237995))) (.fork (.fork (.fork (leaf 4260161) (leaf 114912724066449)) (leaf 46977351692)) (.fork (.fork (leaf 54516201) (leaf 866625127531766708720460546078)) (leaf 35738356211759)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 96218610196615)) (leaf 58384725)) (.fork (.fork (leaf 51910827) (leaf 708149458509379421723259224078)) (leaf 470490374939))) (.fork (.fork (.fork (leaf 4407779) (leaf 128108474425541)) (leaf 396124676821)) (.fork (.fork (leaf 55761537) (leaf 1084509830362490931463398277174)) (leaf 66528306077785))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩,(monoC true 23 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,(endC h 41 true (by decide))⟩,⟨⟨(monoC false 27 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩,(incC false 8 17 3 (by decide +kernel))⟩,⟨⟨(monoC true 17 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 89620063739907)) (leaf 57662313)) (.fork (.fork (leaf 5218911) (leaf 139105066770555)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 4325697) (leaf 123709890961569)) (leaf 51004375112)) (.fork (.fork (leaf 55073325) (leaf 955748349207967563039883952259)) (leaf 56631493189671)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 102815008776219)) (leaf 42548682827)) (.fork (.fork (leaf 53778831) (leaf 817101480593356630685620125706)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4465183) (leaf 132506789388457)) (leaf 440556167885)) (.fork (.fork (leaf 56318661) (leaf 1193447346517305449837751713954)) (leaf 69823350956079))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,(monoC true 27 10 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨⟨(monoC true 20 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 85218258296859)) (leaf 57269049)) (.fork (.fork (leaf 4555249) (leaf 138004481728715)) (leaf 457066963705))) (.fork (.fork (.fork (leaf 4292891) (leaf 120406926319643)) (leaf 48722395174)) (.fork (.fork (leaf 54843921) (leaf 911196409186092210184164016176)) (leaf 52232104501263)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 99517413531813)) (leaf 39192829977)) (.fork (.fork (leaf 53205321) (leaf 762606125262424593148619816980)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4440493) (leaf 130305886822477)) (leaf 419347178255)) (.fork (.fork (leaf 55990941) (leaf 1138976170883411369896697167948)) (leaf 67626072694811))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 11 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,(incC false 23 46 11 (by decide +kernel))⟩,⟨⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 96211495673895)) (leaf 58186665)) (.fork (.fork (leaf 49682331) (leaf 140204578791547)) (leaf 465926415121))) (.fork (.fork (.fork (leaf 4407687) (leaf 124807926014083)) (leaf 52615184480)) (.fork (.fork (leaf 55401045) (leaf 1030033819615609698666218192928)) (leaf 65424633258007)))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 112706183602251)) (leaf 43756789853)) (.fork (.fork (leaf 54172095) (leaf 841863303177095435342177665044)) (leaf 31338296188937))) (.fork (.fork (.fork (leaf 4489633) (leaf 134702859460661)) (leaf 443643552467)) (.fork (leaf 56548065) (leaf 70926620958785))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(monoC false 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 23 47 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 28] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 70926889607277)) (leaf 56875785)) (.fork (.fork (leaf 4506027) (leaf 138001260044443)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 4260119) (leaf 112713163448397)) (leaf 46574649350)) (.fork (.fork (leaf 54483429) (leaf 861672762837928402911926845516)) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 96217938927759)) (leaf 58384695)) (.fork (.fork (leaf 51550335) (leaf 698225385127853240133640929290)) (leaf 467671458581))) (.fork (.fork (.fork (leaf 4407743) (leaf 127008827564131)) (leaf 54628696190)) (.fork (.fork (leaf 55614063) (leaf 1059748007188411278803332268172)) (leaf 66528037642343))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,(monoC true 23 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩,(endC h 26 true (by decide))⟩,⟨⟨(monoC false 25 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 88521357615247)) (leaf 57629541)) (.fork (.fork (leaf 5021876) (leaf 139104127393965)) (leaf 461496689413))) (.fork (.fork (.fork (leaf 4309329) (leaf 123709622493385)) (leaf 50601672770)) (.fork (.fork (leaf 55040553) (leaf 940910596906454227163330347068)) (leaf 56628540203047)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 102814739554331)) (leaf 41877512257)) (.fork (.fork (leaf 53746059) (leaf 807196750615330164414538596358)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4456905) (leaf 132506252353741)) (leaf 437603017411)) (.fork (.fork (leaf 56187573) (leaf 1188499817268455153417153937504)) (leaf 68727597867061))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,(monoC true 27 8 (by decide))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 3, 99] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 85216110813211)) (leaf 57236277)) (.fork (.fork (leaf 4555177) (leaf 138004481663099)) (leaf 455858856691))) (.fork (.fork (.fork (leaf 4276563) (leaf 119311441666247)) (leaf 48453926946)) (.fork (.fork (leaf 54712833) (leaf 901291679798411096616602468428)) (leaf 52228882915351)))) (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 97318524526761)) (leaf 38521659407)) (.fork (.fork (leaf 53002939) (leaf 747768376060085868192602603558)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4424165) (leaf 130304007577645)) (leaf 411695833851)) (.fork (.fork (leaf 55958169) (leaf 1138976170440675999679115264076)) (leaf 67624059232283))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩,(monoC true 25 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,(incC false 18 36 9 (by decide +kernel))⟩,⟨⟨(monoC true 18 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 96210421899303)) (leaf 58022805)) (.fork (.fork (leaf 48731943) (leaf 140204578398331)) (leaf 464718308107))) (.fork (.fork (.fork (leaf 4366867) (leaf 124806583574659)) (leaf 52212482138)) (.fork (.fork (leaf 55269957) (leaf 1025081454921766890906921844766)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 109411004637315)) (leaf 43354087511)) (.fork (.fork (leaf 54139323) (leaf 831958574674898568059919335440)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4489617) (leaf 134702322065461)) (leaf 443375084243)) (.fork (leaf 56515293) (leaf 69826438291503))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩,(monoC true 29 10 (by decide))⟩,⟨⟨(monoC false 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 72020360470531)) (leaf 57056031)) (.fork (.fork (leaf 4530727) (leaf 138003407855771)) (leaf 455321920243))) (.fork (.fork (.fork (leaf 4268551) (leaf 114912858317001)) (leaf 47380054034)) (.fork (.fork (leaf 54548973) (leaf 871577492225609515379708264480)) (leaf 40133852209157)))) (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 96218744414255)) (leaf 58384737)) (.fork (.fork (leaf 52271319) (leaf 747749031476021552104815771662)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4424081) (leaf 129207851573347)) (leaf 400822870753)) (.fork (.fork (leaf 55794309) (leaf 1129066605497276867736515969096)) (leaf 66528440279127))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩,(monoC true 24 6 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,(endC h 47 true (by decide))⟩,⟨⟨(monoC false 29 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,(incC false 11 23 5 (by decide +kernel))⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 95118829920301)) (leaf 57826173)) (.fork (.fork (leaf 47421063) (leaf 139105067163771)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4342043) (leaf 124801751244899)) (leaf 51407077454)) (.fork (.fork (leaf 55204413) (leaf 990405230067978467210733617168)) (leaf 61027123585067)))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 103916265447477)) (leaf 42686259806)) (.fork (.fork (leaf 53942691) (leaf 827006209980988204657079271438)) (leaf 13745036271621))) (.fork (.fork (.fork (leaf 4473257) (leaf 133605897822307)) (leaf 441898509007)) (.fork (.fork (leaf 56351433) (leaf 1228113899115946189564484649072)) (leaf 69825364418591))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,(monoC true 28 9 (by decide))⟩,⟨⟨(monoC false 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩,⟨⟨(monoC true 20 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 85218258542619)) (leaf 57432909)) (.fork (.fork (leaf 4972718) (leaf 138004750229731)) (leaf 457335431929))) (.fork (.fork (.fork (leaf 4292929) (leaf 120409073868827)) (leaf 49796268086)) (.fork (.fork (leaf 54876693) (leaf 931005867666333557035696324664)) (leaf 52232641372183)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 100615985488007)) (leaf 40132468775)) (.fork (.fork (leaf 53401953) (leaf 767577834835439091427274276902)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4440549) (leaf 132503030833321)) (leaf 435857973953)) (.fork (.fork (leaf 56122029) (leaf 1158785629216065251710269030484)) (leaf 67626341195803))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 26 7 (by decide))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel))⟩,(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨⟨(monoC true 19 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 96214716899343)) (leaf 58219437)) (.fork (.fork (leaf 50436087) (leaf 140204713140347)) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4407711) (leaf 125907840344261)) (leaf 53286355050)) (.fork (.fork (leaf 55433817) (leaf 1049828770395719859609753681960)) (leaf 65427989127267)))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 112707257344075)) (leaf 44562194537)) (.fork (.fork (leaf 54319569) (leaf 841863304062557166928214392852)) (leaf 35736342732825))) (.fork (.fork (.fork (leaf 4489677) (leaf 137997098901563)) (leaf 443912020691)) (.fork (leaf 56695539) (leaf 70926621122649))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩,(monoC true 30 11 (by decide))⟩,⟨⟨(monoC false 19 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩,(incC true 8 16 7 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 70926889590849)) (leaf 56859399)) (.fork (.fork (leaf 4497955) (leaf 137997233119323)) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4243837) (leaf 112711552868493)) (leaf 46173003905)) (.fork (.fork (leaf 54368727) (leaf 861672762837928402911926845468)) (leaf 35737953542169)))) (.fork (.fork (.fork (.fork (leaf 6425) (leaf 96217938911367)) (leaf 58384693)) (.fork (.fork (leaf 51370089) (leaf 693292364427837485998026178580)) (leaf 467537224469))) (.fork (.fork (.fork (leaf 4407735) (leaf 125909316690019)) (leaf 54494462076)) (.fork (.fork (leaf 55597677) (leaf 1054795642494563965795006758954)) (leaf 66526963769369))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩,(monoC true 23 5 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h false),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,(endC h 25 true (by decide))⟩,⟨⟨(monoC false 24 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 87421577486363)) (leaf 57613155)) (.fork (.fork (leaf 5021748) (leaf 139100905971885)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4301323) (leaf 123709085573325)) (leaf 50198970428)) (.fork (.fork (leaf 55024167) (leaf 935920755438411884356153589818)) (leaf 53332690051161)))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 101717107974313)) (leaf 41743278143)) (.fork (.fork (leaf 53598585) (leaf 792339658304644129070137147440)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4456873) (leaf 132505178595533)) (leaf 437468783299)) (.fork (.fork (leaf 56171187) (leaf 1188499817268446144018875940960)) (leaf 68727060930605))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,(monoC true 27 7 (by decide))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩,(carry (missingC h 29 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 85214231765019)) (leaf 57105189)) (.fork (.fork (leaf 4538825) (leaf 138004481400955)) (leaf 455724622579))) (.fork (.fork (.fork (leaf 4276533) (leaf 117111747322053)) (leaf 48319692832)) (.fork (.fork (leaf 54696447) (leaf 886434585716887172541300916262)) (leaf 52228882915343)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 97318390276241)) (leaf 38118957065)) (.fork (.fork (leaf 52822711) (leaf 747768376060085868192602603534)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4424109) (leaf 130303738880045)) (leaf 408608449269)) (.fork (.fork (leaf 55941783) (leaf 1134023806189564056888371396682)) (leaf 67623924949019))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,(monoC true 24 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩,(carry (missingC h 15 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,(incC false 16 33 8 (by decide +kernel))⟩,⟨⟨(monoC true 18 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 96210421899279)) (leaf 58006419)) (.fork (.fork (leaf 47961801) (leaf 140204577906811)) (leaf 464584073995))) (.fork (.fork (.fork (leaf 4358523) (leaf 124806046703747)) (leaf 51944013910)) (.fork (.fork (leaf 55253571) (leaf 1015176725534081272640691126410)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 107213323526147)) (leaf 43219853397)) (.fork (.fork (leaf 54122937) (leaf 831958574084535202057401466896)) (leaf 25841409253391))) (.fork (.fork (.fork (leaf 4473317) (leaf 133606435217507)) (leaf 442301211343)) (.fork (leaf 56498907) (leaf 69825498701911))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(monoC false 6 1 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 7 14 6 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 72019286728707)) (leaf 56924943)) (.fork (.fork (leaf 4522465) (leaf 138003407790235)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4260199) (leaf 114912858316945)) (leaf 47245819920)) (.fork (.fork (leaf 54532587) (leaf 866625127531766708720460546126)) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 96218744217647)) (leaf 58384727)) (.fork (.fork (leaf 52091073) (leaf 742796666782183246296282071052)) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4407799) (leaf 129207851311203)) (leaf 397735486167)) (.fork (.fork (leaf 55777923) (leaf 1104319288916514748262167855166)) (leaf 66528440279095))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 23 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩,⟨⟨(monoC false 28 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,(incC false 9 18 4 (by decide +kernel))⟩,⟨⟨(monoC true 17 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 95115071037483)) (leaf 57809787)) (.fork (.fork (leaf 47235773) (leaf 139105067032699)) (leaf 463107498759))) (.fork (.fork (.fork (leaf 4334095) (leaf 123710025097375)) (leaf 51138609226)) (.fork (.fork (leaf 55089711) (leaf 965653078595662189055595044870)) (leaf 57731273482279)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 103915459813421)) (leaf 42682916941)) (.fork (.fork (leaf 53926305) (leaf 822024830477183337389646970892)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4473219) (leaf 132507057627309)) (leaf 440690401997)) (.fork (.fork (leaf 56335047) (leaf 1198399711211152762293703704676)) (leaf 69825364353055))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(monoC true 28 8 (by decide))⟩,⟨⟨(incC false 2 5 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,(carry (bothC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 85218258313243)) (leaf 57285435)) (.fork (.fork (leaf 4563499) (leaf 138004616012003)) (leaf 457201197817))) (.fork (.fork (.fork (leaf 4292909) (leaf 120407194820635)) (leaf 49393565744)) (.fork (.fork (leaf 54860307) (leaf 931005867666333555936184696888)) (leaf 52232238784583)))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 99517815234611)) (leaf 39729766433)) (.fork (.fork (leaf 53385567) (leaf 767577834835439091427274178582)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4440525) (leaf 130307497500845)) (leaf 434381398715)) (.fork (.fork (leaf 56007327) (leaf 1138976170883411369896697168012)) (leaf 67626206978075))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,(monoC true 25 9 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 23 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 96211495673899)) (leaf 58203051)) (.fork (.fork (leaf 50059209) (leaf 140204578857083)) (leaf 466060649233))) (.fork (.fork (.fork (leaf 4407707) (leaf 124808194449539)) (leaf 52883652708)) (.fork (.fork (leaf 55417431) (leaf 1044890913106887354177939357734)) (leaf 65427854876711)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 112706183635021)) (leaf 43891023967)) (.fork (.fork (leaf 54303183) (leaf 841863304062557165278745624596)) (leaf 34637770743847))) (.fork (.fork (.fork (leaf 4489645) (leaf 134705544077493)) (leaf 443777786579)) (.fork (leaf 56679153) (leaf 70926621089857))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩,(monoC true 30 10 (by decide))⟩,⟨⟨(monoC false 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 70927023808577)) (leaf 56892171)) (.fork (.fork (leaf 4506097) (leaf 138001260109979)) (leaf 452503003883))) (.fork (.fork (.fork (leaf 4260121) (leaf 114912723574861)) (leaf 46843117578)) (.fork (.fork (leaf 54499815) (leaf 866625126424957557949212508190)) (leaf 35738356146207)))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 96218475782191)) (leaf 58384705)) (.fork (.fork (leaf 51730581) (leaf 703197093815532109814848192524)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4407755) (leaf 128108474212521)) (leaf 394513867473)) (.fork (.fork (leaf 55630449) (leaf 1084492905179650891422031331382)) (leaf 66528305913909))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 15, 111] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩,(endC h 31 true (by decide))⟩,⟨⟨(monoC false 26 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,(incC false 7 15 2 (by decide +kernel))⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 89619258433539)) (leaf 57645927)) (.fork (.fork (leaf 5218380) (leaf 139104664461493)) (leaf 461630923525))) (.fork (.fork (.fork (leaf 4309361) (leaf 123709890928845)) (leaf 50735906884)) (.fork (.fork (leaf 55056939) (leaf 945862961526514563876414799934)) (leaf 56630687948871)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 102814740275227)) (leaf 42280214599)) (.fork (.fork (leaf 53762445) (leaf 817101480593356629586108497930)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4456945) (leaf 132506789159081)) (leaf 440421933773)) (.fork (.fork (leaf 56302275) (leaf 1188499817268455153417691201632)) (leaf 68727732019293))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨⟨(monoC true 20 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 85216110829595)) (leaf 57252663)) (.fork (.fork (leaf 4555235) (leaf 138004481728683)) (leaf 456932729593))) (.fork (.fork (.fork (leaf 4276601) (leaf 120406925860891)) (leaf 48588161060)) (.fork (.fork (leaf 54729219) (leaf 911196409186092210183895384112)) (leaf 52229017165851)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 99513654485043)) (leaf 39058595863)) (.fork (.fork (leaf 53188935) (leaf 757673105447744466510940487698)) (leaf 473577759523))) (.fork (.fork (.fork (leaf 4432411) (leaf 130304812884013)) (leaf 414783218435)) (.fork (.fork (leaf 55974555) (leaf 1138976170883411369896696709196)) (leaf 67624193450011))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩,(monoC true 25 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 17 35 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,(incC false 20 40 10 (by decide +kernel))⟩,⟨⟨(monoC true 18 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 96211495673871)) (leaf 58039191)) (.fork (.fork (leaf 49108821) (leaf 140204578660475)) (leaf 464852542219))) (.fork (.fork (.fork (leaf 4407683) (leaf 124807791796355)) (leaf 52480950366)) (.fork (.fork (leaf 55384659) (leaf 1030024147065341137164166103072)) (leaf 62129856897071)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 109412615250051)) (leaf 43488321625)) (.fork (.fork (leaf 54155709) (leaf 836910939368709852820780105746)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 4489627) (leaf 134702591025205)) (leaf 443509318355)) (.fork (leaf 56531679) (leaf 69827109511271))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(monoC true 29 11 (by decide))⟩,⟨⟨(monoC false 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 15 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 72022507954179)) (leaf 57072417)) (.fork (.fork (leaf 4538755) (leaf 138003542139035)) (leaf 455456154355))) (.fork (.fork (.fork (leaf 4276505) (leaf 114912858317003)) (leaf 48051224604)) (.fork (.fork (leaf 54663675) (leaf 871577492225609516479488327712)) (leaf 48929945346057)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 96218744414351)) (leaf 58384753)) (.fork (.fork (leaf 52451565) (leaf 747768374289135386171611070478)) (leaf 470893077275))) (.fork (.fork (.fork (leaf 4424097) (leaf 129207986053219)) (leaf 403910255337)) (.fork (.fork (leaf 55810695) (leaf 1129071441200555326253214793800)) (leaf 66528440393817))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩,(monoC true 24 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,(endC h 55 true (by decide))⟩,⟨⟨(monoC false 30 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(incC false 13 27 6 (by decide +kernel))⟩,⟨⟨(monoC true 17 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 95119231787051)) (leaf 57842559)) (.fork (.fork (leaf 47601309) (leaf 139105067229307)) (leaf 464315605771))) (.fork (.fork (.fork (leaf 4342113) (leaf 124802288115811)) (leaf 51675545682)) (.fork (.fork (leaf 55220799) (leaf 990414902064831194602836918288)) (leaf 61029808201775)))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 107211444477955)) (leaf 42817151055)) (.fork (.fork (leaf 53959077) (leaf 827006209981051255051862458382)) (leaf 17044242358287))) (.fork (.fork (.fork (leaf 4473289) (leaf 133605898084451)) (leaf 442032743119)) (.fork (.fork (leaf 56367819) (leaf 1228113899115955198962762645616)) (leaf 69825364418639))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩,(monoC true 28 10 (by decide))⟩,⟨⟨(monoC false 4 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 85222151577731)) (leaf 57449295)) (.fork (.fork (leaf 5014110) (leaf 138005018271867)) (leaf 460020114175))) (.fork (.fork (.fork (leaf 4292973) (leaf 123709085556881)) (leaf 49930502200)) (.fork (.fork (leaf 54893079) (leaf 931005867666333557036501631032)) (leaf 53330676293657)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 100616656707719)) (leaf 40669405231)) (.fork (.fork (leaf 53565813) (leaf 792339655980340863884071403552)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4456849) (leaf 132505178579089)) (leaf 435992208065)) (.fork (.fork (leaf 56138415) (leaf 1158785629363639204299945443412)) (leaf 68725718491165))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 27 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,(incC true 3 7 3 (by decide +kernel))⟩,⟨⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 96214716899367)) (leaf 58383297)) (.fork (.fork (leaf 50812965) (leaf 668530540958528860065840054278)) (leaf 466329117457))) (.fork (.fork (.fork (leaf 4407719) (leaf 125908377247941)) (leaf 53689057392)) (.fork (.fork (leaf 55450203) (leaf 1049843277505555235159850156072)) (leaf 66526426865689)))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 112707257376845)) (leaf 45099130993)) (.fork (.fork (leaf 54335955) (leaf 846815668756404478836625522758)) (leaf 35736342749209))) (.fork (.fork (.fork (leaf 4489697) (leaf 137997098901595)) (leaf 450892194535)) (.fork (leaf 56711925) (leaf 70926621122665))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(monoC false 21 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 70926621139061)) (leaf 56728311)) (.fork (.fork (leaf 4489713) (leaf 137997233119291)) (leaf 451026428647))) (.fork (.fork (.fork (leaf 4243835) (leaf 112707257475149)) (leaf 45636067449)) (.fork (.fork (leaf 54352341) (leaf 861672761804897222335639683100)) (leaf 35737416622125)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 96214716899371)) (leaf 58384685)) (.fork (.fork (leaf 50993211) (leaf 688339999733990172990103502854)) (leaf 467402990357))) (.fork (.fork (.fork (leaf 4407723) (leaf 125909316427875)) (leaf 53823291506)) (.fork (.fork (leaf 55581291) (leaf 1049843277800734667185862017064)) (leaf 66526426882073))))) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 87420906365063)) (leaf 57465681)) (.fork (.fork (leaf 5014111) (leaf 138005018534011)) (leaf 460154348287))) (.fork (.fork (.fork (leaf 4292987) (leaf 123709085556937)) (leaf 50064736314)) (.fork (.fork (leaf 54909465) (leaf 931005867666333557036501762104)) (leaf 53332555702301)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 100617059377319)) (leaf 41206341687)) (.fork (.fork (leaf 53582199) (leaf 792339658304644127970357018656)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4456865) (leaf 132505178579145)) (leaf 437334549187)) (.fork (.fork (leaf 56154801) (leaf 1188490447982663666200514658400)) (leaf 68726792233005)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 80823165411331)) (leaf 57088803)) (.fork (.fork (leaf 4538769) (leaf 138003676356763)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 4276531) (leaf 116008879808643)) (leaf 48185458718)) (.fork (.fork (leaf 54680061) (leaf 871577492225609516479488393248)) (leaf 48930482233353)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 97318390046765)) (leaf 58399683)) (.fork (.fork (leaf 52631811) (leaf 747768376060085868192602570766)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4424105) (leaf 130303738617901)) (leaf 405521064685)) (.fork (.fork (leaf 55827081) (leaf 1129071441495734758279226654792)) (leaf 67623924883483))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 96210421866511)) (leaf 57990033)) (.fork (.fork (leaf 47781555) (leaf 140202833862815)) (leaf 464449839883))) (.fork (.fork (.fork (leaf 4358465) (leaf 124805778268291)) (leaf 51809779796)) (.fork (.fork (leaf 55237185) (leaf 990414902064898750246514917392)) (leaf 61029808365607)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 107212249784323)) (leaf 42951385169)) (.fork (.fork (leaf 53975463) (leaf 827006209981051255601953849414)) (leaf 18143619768329))) (.fork (.fork (.fork (leaf 4473301) (leaf 133606032564323)) (leaf 442166977231)) (.fork (.fork (leaf 56482521) (leaf 1242968575382764907675556429942)) (leaf 69825498701855))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 72018749857795)) (leaf 56908557)) (.fork (.fork (leaf 4522395) (leaf 138001394393243)) (leaf 452637237995))) (.fork (.fork (.fork (leaf 4260161) (leaf 114912724066449)) (leaf 46977351692)) (.fork (.fork (leaf 54516201) (leaf 866625127531766708720460546078)) (leaf 35738356211759)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 96218610196615)) (leaf 58384725)) (.fork (.fork (leaf 51910827) (leaf 708149458509379421723259224078)) (leaf 470490374939))) (.fork (.fork (.fork (leaf 4407779) (leaf 128108474425541)) (leaf 396124676821)) (.fork (.fork (leaf 55761537) (leaf 1084509830362490931463398277174)) (leaf 66528306077785))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 89620063739907)) (leaf 57662313)) (.fork (.fork (leaf 5218911) (leaf 139105066770555)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 4325697) (leaf 123709890961569)) (leaf 51004375112)) (.fork (.fork (leaf 55073325) (leaf 955748349207967563039883952259)) (leaf 56631493189671)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 102815008776219)) (leaf 42548682827)) (.fork (.fork (leaf 53778831) (leaf 817101480593356630685620125706)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4465183) (leaf 132506789388457)) (leaf 440556167885)) (.fork (.fork (leaf 56318661) (leaf 1193447346517305449837751713954)) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 85218258296859)) (leaf 57269049)) (.fork (.fork (leaf 4555249) (leaf 138004481728715)) (leaf 457066963705))) (.fork (.fork (.fork (leaf 4292891) (leaf 120406926319643)) (leaf 48722395174)) (.fork (.fork (leaf 54843921) (leaf 911196409186092210184164016176)) (leaf 52232104501263)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 99517413531813)) (leaf 39192829977)) (.fork (.fork (leaf 53205321) (leaf 762606125262424593148619816980)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4440493) (leaf 130305886822477)) (leaf 419347178255)) (.fork (.fork (leaf 55990941) (leaf 1138976170883411369896697167948)) (leaf 67626072694811))))) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 96211495673895)) (leaf 58186665)) (.fork (.fork (leaf 49682331) (leaf 140204578791547)) (leaf 465926415121))) (.fork (.fork (.fork (leaf 4407687) (leaf 124807926014083)) (leaf 52615184480)) (.fork (.fork (leaf 55401045) (leaf 1030033819615609698666218192928)) (leaf 65424633258007)))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 112706183602251)) (leaf 43756789853)) (.fork (.fork (leaf 54172095) (leaf 841863303177095435342177665044)) (leaf 31338296188937))) (.fork (.fork (.fork (leaf 4489633) (leaf 134702859460661)) (leaf 443643552467)) (.fork (leaf 56548065) (leaf 70926620958785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 70926889607277)) (leaf 56875785)) (.fork (.fork (leaf 4506027) (leaf 138001260044443)) (leaf 452368769771))) (.fork (.fork (.fork (leaf 4260119) (leaf 112713163448397)) (leaf 46574649350)) (.fork (.fork (leaf 54483429) (leaf 861672762837928402911926845516)) (leaf 35738221977645)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 96217938927759)) (leaf 58384695)) (.fork (.fork (leaf 51550335) (leaf 698225385127853240133640929290)) (leaf 467671458581))) (.fork (.fork (.fork (leaf 4407743) (leaf 127008827564131)) (leaf 54628696190)) (.fork (.fork (leaf 55614063) (leaf 1059748007188411278803332268172)) (leaf 66528037642343))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 88521357615247)) (leaf 57629541)) (.fork (.fork (leaf 5021876) (leaf 139104127393965)) (leaf 461496689413))) (.fork (.fork (.fork (leaf 4309329) (leaf 123709622493385)) (leaf 50601672770)) (.fork (.fork (leaf 55040553) (leaf 940910596906454227163330347068)) (leaf 56628540203047)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 102814739554331)) (leaf 41877512257)) (.fork (.fork (leaf 53746059) (leaf 807196750615330164414538596358)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4456905) (leaf 132506252353741)) (leaf 437603017411)) (.fork (.fork (leaf 56187573) (leaf 1188499817268455153417153937504)) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 85216110813211)) (leaf 57236277)) (.fork (.fork (leaf 4555177) (leaf 138004481663099)) (leaf 455858856691))) (.fork (.fork (.fork (leaf 4276563) (leaf 119311441666247)) (leaf 48453926946)) (.fork (.fork (leaf 54712833) (leaf 901291679798411096616602468428)) (leaf 52228882915351)))) (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 97318524526761)) (leaf 38521659407)) (.fork (.fork (leaf 53002939) (leaf 747768376060085868192602603558)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4424165) (leaf 130304007577645)) (leaf 411695833851)) (.fork (.fork (leaf 55958169) (leaf 1138976170440675999679115264076)) (leaf 67624059232283))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 96210421899303)) (leaf 58022805)) (.fork (.fork (leaf 48731943) (leaf 140204578398331)) (leaf 464718308107))) (.fork (.fork (.fork (leaf 4366867) (leaf 124806583574659)) (leaf 52212482138)) (.fork (.fork (leaf 55269957) (leaf 1025081454921766890906921844766)) (leaf 62129722466349)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 109411004637315)) (leaf 43354087511)) (.fork (.fork (leaf 54139323) (leaf 831958574674898568059919335440)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4489617) (leaf 134702322065461)) (leaf 443375084243)) (.fork (leaf 56515293) (leaf 69826438291503))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 72020360470531)) (leaf 57056031)) (.fork (.fork (leaf 4530727) (leaf 138003407855771)) (leaf 455321920243))) (.fork (.fork (.fork (leaf 4268551) (leaf 114912858317001)) (leaf 47380054034)) (.fork (.fork (leaf 54548973) (leaf 871577492225609515379708264480)) (leaf 40133852209157)))) (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 96218744414255)) (leaf 58384737)) (.fork (.fork (leaf 52271319) (leaf 747749031476021552104815771662)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4424081) (leaf 129207851573347)) (leaf 400822870753)) (.fork (.fork (leaf 55794309) (leaf 1129066605497276867736515969096)) (leaf 66528440279127))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 95118829920301)) (leaf 57826173)) (.fork (.fork (leaf 47421063) (leaf 139105067163771)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4342043) (leaf 124801751244899)) (leaf 51407077454)) (.fork (.fork (leaf 55204413) (leaf 990405230067978467210733617168)) (leaf 61027123585067)))) (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 103916265447477)) (leaf 42686259806)) (.fork (.fork (leaf 53942691) (leaf 827006209980988204657079271438)) (leaf 13745036271621))) (.fork (.fork (.fork (leaf 4473257) (leaf 133605897822307)) (leaf 441898509007)) (.fork (.fork (leaf 56351433) (leaf 1228113899115946189564484649072)) (leaf 69825364418591)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 85218258542619)) (leaf 57432909)) (.fork (.fork (leaf 4972718) (leaf 138004750229731)) (leaf 457335431929))) (.fork (.fork (.fork (leaf 4292929) (leaf 120409073868827)) (leaf 49796268086)) (.fork (.fork (leaf 54876693) (leaf 931005867666333557035696324664)) (leaf 52232641372183)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 100615985488007)) (leaf 40132468775)) (.fork (.fork (leaf 53401953) (leaf 767577834835439091427274276902)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4440549) (leaf 132503030833321)) (leaf 435857973953)) (.fork (.fork (leaf 56122029) (leaf 1158785629216065251710269030484)) (leaf 67626341195803))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 96214716899343)) (leaf 58219437)) (.fork (.fork (leaf 50436087) (leaf 140204713140347)) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4407711) (leaf 125907840344261)) (leaf 53286355050)) (.fork (.fork (leaf 55433817) (leaf 1049828770395719859609753681960)) (leaf 65427989127267)))) (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 112707257344075)) (leaf 44562194537)) (.fork (.fork (leaf 54319569) (leaf 841863304062557166928214392852)) (leaf 35736342732825))) (.fork (.fork (.fork (leaf 4489677) (leaf 137997098901563)) (leaf 443912020691)) (.fork (leaf 56695539) (leaf 70926621122649))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 70926889590849)) (leaf 56859399)) (.fork (.fork (leaf 4497955) (leaf 137997233119323)) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4243837) (leaf 112711552868493)) (leaf 46173003905)) (.fork (.fork (leaf 54368727) (leaf 861672762837928402911926845468)) (leaf 35737953542169)))) (.fork (.fork (.fork (.fork (leaf 6425) (leaf 96217938911367)) (leaf 58384693)) (.fork (.fork (leaf 51370089) (leaf 693292364427837485998026178580)) (leaf 467537224469))) (.fork (.fork (.fork (leaf 4407735) (leaf 125909316690019)) (leaf 54494462076)) (.fork (.fork (leaf 55597677) (leaf 1054795642494563965795006758954)) (leaf 66526963769369))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 87421577486363)) (leaf 57613155)) (.fork (.fork (leaf 5021748) (leaf 139100905971885)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4301323) (leaf 123709085573325)) (leaf 50198970428)) (.fork (.fork (leaf 55024167) (leaf 935920755438411884356153589818)) (leaf 53332690051161)))) (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 101717107974313)) (leaf 41743278143)) (.fork (.fork (leaf 53598585) (leaf 792339658304644129070137147440)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4456873) (leaf 132505178595533)) (leaf 437468783299)) (.fork (.fork (leaf 56171187) (leaf 1188499817268446144018875940960)) (leaf 68727060930605)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 85214231765019)) (leaf 57105189)) (.fork (.fork (leaf 4538825) (leaf 138004481400955)) (leaf 455724622579))) (.fork (.fork (.fork (leaf 4276533) (leaf 117111747322053)) (leaf 48319692832)) (.fork (.fork (leaf 54696447) (leaf 886434585716887172541300916262)) (leaf 52228882915343)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 97318390276241)) (leaf 38118957065)) (.fork (.fork (leaf 52822711) (leaf 747768376060085868192602603534)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4424109) (leaf 130303738880045)) (leaf 408608449269)) (.fork (.fork (leaf 55941783) (leaf 1134023806189564056888371396682)) (leaf 67623924949019))))) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 96210421899279)) (leaf 58006419)) (.fork (.fork (leaf 47961801) (leaf 140204577906811)) (leaf 464584073995))) (.fork (.fork (.fork (leaf 4358523) (leaf 124806046703747)) (leaf 51944013910)) (.fork (.fork (leaf 55253571) (leaf 1015176725534081272640691126410)) (leaf 62128917192783)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 107213323526147)) (leaf 43219853397)) (.fork (.fork (leaf 54122937) (leaf 831958574084535202057401466896)) (leaf 25841409253391))) (.fork (.fork (.fork (leaf 4473317) (leaf 133606435217507)) (leaf 442301211343)) (.fork (leaf 56498907) (leaf 69825498701911))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 72019286728707)) (leaf 56924943)) (.fork (.fork (leaf 4522465) (leaf 138003407790235)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4260199) (leaf 114912858316945)) (leaf 47245819920)) (.fork (.fork (leaf 54532587) (leaf 866625127531766708720460546126)) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 96218744217647)) (leaf 58384727)) (.fork (.fork (leaf 52091073) (leaf 742796666782183246296282071052)) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4407799) (leaf 129207851311203)) (leaf 397735486167)) (.fork (.fork (leaf 55777923) (leaf 1104319288916514748262167855166)) (leaf 66528440279095))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 95115071037483)) (leaf 57809787)) (.fork (.fork (leaf 47235773) (leaf 139105067032699)) (leaf 463107498759))) (.fork (.fork (.fork (leaf 4334095) (leaf 123710025097375)) (leaf 51138609226)) (.fork (.fork (leaf 55089711) (leaf 965653078595662189055595044870)) (leaf 57731273482279)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 103915459813421)) (leaf 42682916941)) (.fork (.fork (leaf 53926305) (leaf 822024830477183337389646970892)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4473219) (leaf 132507057627309)) (leaf 440690401997)) (.fork (.fork (leaf 56335047) (leaf 1198399711211152762293703704676)) (leaf 69825364353055)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 85218258313243)) (leaf 57285435)) (.fork (.fork (leaf 4563499) (leaf 138004616012003)) (leaf 457201197817))) (.fork (.fork (.fork (leaf 4292909) (leaf 120407194820635)) (leaf 49393565744)) (.fork (.fork (leaf 54860307) (leaf 931005867666333555936184696888)) (leaf 52232238784583)))) (.fork (.fork (.fork (.fork (leaf 4211039) (leaf 99517815234611)) (leaf 39729766433)) (.fork (.fork (leaf 53385567) (leaf 767577834835439091427274178582)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4440525) (leaf 130307497500845)) (leaf 434381398715)) (.fork (.fork (leaf 56007327) (leaf 1138976170883411369896697168012)) (leaf 67626206978075))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 96211495673899)) (leaf 58203051)) (.fork (.fork (leaf 50059209) (leaf 140204578857083)) (leaf 466060649233))) (.fork (.fork (.fork (leaf 4407707) (leaf 124808194449539)) (leaf 52883652708)) (.fork (.fork (leaf 55417431) (leaf 1044890913106887354177939357734)) (leaf 65427854876711)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 112706183635021)) (leaf 43891023967)) (.fork (.fork (leaf 54303183) (leaf 841863304062557165278745624596)) (leaf 34637770743847))) (.fork (.fork (.fork (leaf 4489645) (leaf 134705544077493)) (leaf 443777786579)) (.fork (leaf 56679153) (leaf 70926621089857)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 70927023808577)) (leaf 56892171)) (.fork (.fork (leaf 4506097) (leaf 138001260109979)) (leaf 452503003883))) (.fork (.fork (.fork (leaf 4260121) (leaf 114912723574861)) (leaf 46843117578)) (.fork (.fork (leaf 54499815) (leaf 866625126424957557949212508190)) (leaf 35738356146207)))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 96218475782191)) (leaf 58384705)) (.fork (.fork (leaf 51730581) (leaf 703197093815532109814848192524)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4407755) (leaf 128108474212521)) (leaf 394513867473)) (.fork (.fork (leaf 55630449) (leaf 1084492905179650891422031331382)) (leaf 66528305913909))))) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 89619258433539)) (leaf 57645927)) (.fork (.fork (leaf 5218380) (leaf 139104664461493)) (leaf 461630923525))) (.fork (.fork (.fork (leaf 4309361) (leaf 123709890928845)) (leaf 50735906884)) (.fork (.fork (leaf 55056939) (leaf 945862961526514563876414799934)) (leaf 56630687948871)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 102814740275227)) (leaf 42280214599)) (.fork (.fork (leaf 53762445) (leaf 817101480593356629586108497930)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4456945) (leaf 132506789159081)) (leaf 440421933773)) (.fork (.fork (leaf 56302275) (leaf 1188499817268455153417691201632)) (leaf 68727732019293)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 85216110829595)) (leaf 57252663)) (.fork (.fork (leaf 4555235) (leaf 138004481728683)) (leaf 456932729593))) (.fork (.fork (.fork (leaf 4276601) (leaf 120406925860891)) (leaf 48588161060)) (.fork (.fork (leaf 54729219) (leaf 911196409186092210183895384112)) (leaf 52229017165851)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 99513654485043)) (leaf 39058595863)) (.fork (.fork (leaf 53188935) (leaf 757673105447744466510940487698)) (leaf 473577759523))) (.fork (.fork (.fork (leaf 4432411) (leaf 130304812884013)) (leaf 414783218435)) (.fork (.fork (leaf 55974555) (leaf 1138976170883411369896696709196)) (leaf 67624193450011))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 96211495673871)) (leaf 58039191)) (.fork (.fork (leaf 49108821) (leaf 140204578660475)) (leaf 464852542219))) (.fork (.fork (.fork (leaf 4407683) (leaf 124807791796355)) (leaf 52480950366)) (.fork (.fork (leaf 55384659) (leaf 1030024147065341137164166103072)) (leaf 62129856897071)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 109412615250051)) (leaf 43488321625)) (.fork (.fork (leaf 54155709) (leaf 836910939368709852820780105746)) (leaf 30238650343447))) (.fork (.fork (.fork (leaf 4489627) (leaf 134702591025205)) (leaf 443509318355)) (.fork (leaf 56531679) (leaf 69827109511271))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 72022507954179)) (leaf 57072417)) (.fork (.fork (leaf 4538755) (leaf 138003542139035)) (leaf 455456154355))) (.fork (.fork (.fork (leaf 4276505) (leaf 114912858317003)) (leaf 48051224604)) (.fork (.fork (leaf 54663675) (leaf 871577492225609516479488327712)) (leaf 48929945346057)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 96218744414351)) (leaf 58384753)) (.fork (.fork (leaf 52451565) (leaf 747768374289135386171611070478)) (leaf 470893077275))) (.fork (.fork (.fork (leaf 4424097) (leaf 129207986053219)) (leaf 403910255337)) (.fork (.fork (leaf 55810695) (leaf 1129071441200555326253214793800)) (leaf 66528440393817))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 95119231787051)) (leaf 57842559)) (.fork (.fork (leaf 47601309) (leaf 139105067229307)) (leaf 464315605771))) (.fork (.fork (.fork (leaf 4342113) (leaf 124802288115811)) (leaf 51675545682)) (.fork (.fork (leaf 55220799) (leaf 990414902064831194602836918288)) (leaf 61029808201775)))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 107211444477955)) (leaf 42817151055)) (.fork (.fork (leaf 53959077) (leaf 827006209981051255051862458382)) (leaf 17044242358287))) (.fork (.fork (.fork (leaf 4473289) (leaf 133605898084451)) (leaf 442032743119)) (.fork (.fork (leaf 56367819) (leaf 1228113899115955198962762645616)) (leaf 69825364418639)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 85222151577731)) (leaf 57449295)) (.fork (.fork (leaf 5014110) (leaf 138005018271867)) (leaf 460020114175))) (.fork (.fork (.fork (leaf 4292973) (leaf 123709085556881)) (leaf 49930502200)) (.fork (.fork (leaf 54893079) (leaf 931005867666333557036501631032)) (leaf 53330676293657)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 100616656707719)) (leaf 40669405231)) (.fork (.fork (leaf 53565813) (leaf 792339655980340863884071403552)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4456849) (leaf 132505178579089)) (leaf 435992208065)) (.fork (.fork (leaf 56138415) (leaf 1158785629363639204299945443412)) (leaf 68725718491165))))) (.fork (.fork (.fork (.fork (.fork (leaf 681) (leaf 96214716899367)) (leaf 58383297)) (.fork (.fork (leaf 50812965) (leaf 668530540958528860065840054278)) (leaf 466329117457))) (.fork (.fork (.fork (leaf 4407719) (leaf 125908377247941)) (leaf 53689057392)) (.fork (.fork (leaf 55450203) (leaf 1049843277505555235159850156072)) (leaf 66526426865689)))) (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 112707257376845)) (leaf 45099130993)) (.fork (.fork (leaf 54335955) (leaf 846815668756404478836625522758)) (leaf 35736342749209))) (.fork (.fork (.fork (leaf 4489697) (leaf 137997098901595)) (leaf 450892194535)) (.fork (leaf 56711925) (leaf 70926621122665))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xb7c14e828b08c6114c2e385bd0186035c06846058002002c204840b081e0a1c150860302be05940b582f505f205ec0b7818502d2063c0b1819903460c140dc86050c0e070c18781bb054a0c1c2378471034a0a14146819b02a6064416d818702b205f417182f702c205b40b346078002002c001800700260014204840b06d20dac1c68381098a006c00e8027006e096413285f302460e0c1c283750bee17e42fd85fd07f217d402f808100e60234031806500ce01a4035806d010a022c2af8389070e15142a382790c02156420083fd078e0ffc2a1858504ae1504240854b06f60eb42c983a703960c640ea82a9063e123415646058002002c003801300221024205840f06da12b4257828705420ad402282510bf617f41fd8609057a181415f860b054a13bc237847105820a14146815305ca0b6c0ac82df05c60a2c0b0845302ce181c0b6852505ee0b0c0be8363030e08d40c8835b03360d4c0d2834b060e085c0dd8343038608140e5833103aa07cc0f481de8c1700040058003000e004c002840908160da41b5838d0702131400b801b003a009c014803700820a8415a825304b209942f9812307060e141ba85f70bf217ec2fe828307f217d402f808100e60234031806500ce01a4035806d010a022c2af8389070e15142a382790c02156420083fd078e0ffc2a1858504ae1504240854b06f60eb42c98267074e180c0af816506220c3c0dd81cb06320c1c0ea82a9034a077c18f819b03d20c94156819103e60ac40c38331092605f419d82f705720bb425282910b9a12ac07785e7020603fa302c00100160014008840f071a0e0400b802700820a8412982650be6048c0928383070a11642fc85fd05060fec2fa805f00e601ac2af838909ba13ac30382a506220c3c0dd8319060e0aa417f84e7053a17b423181010b82040c07646078002002c001800f00260014008840908160da41b5836d0702005c0138037050e094c13285f302460e0c1c285f70bf217f42fa805f00e60194035855f070e15142a38279096e12ec2378471050a0a340a982e505b6056416f82e30516058424181670bb60bbc06d829101d2037c2d884250b5d1826000800b00120054001800700260014008840908161034207836906d60e341c084af098a005c00d801d004e00a401b804105420ad4022825304b209942f9812307060e141ba85f70bf217ec2fe8283080e0fec1fc85f500be0204039808d00c60194033806900d601b4042808b0abe0e241c385450a8e09e4300855908020ff41e383ff0a86161412b85410902152c1bd83ad0b26099c1d3860302be05940b5851b0a3a14b429c84f3099a132c26782c3058a0b04152829505760d9c17a836102f608cc0c28359031e08940cc821f0346086418283450372081c1878333039607d40ea81eb03be0c7c0f081e9064a0ab40eb81f305620c6419882a9040a0cec249848d06860ae410b84a5043a17341a880ef057e040c26e81010bdd180e000800b0812102c143815502ae056c1708159051a0b6c2088153050917fe0038013095a130c26682bb057a0d141a682188c030004005800700260014205840d070212bc01382650be6048c0928383070a17e42fe85f500be028403980a300d602442af838908b6155a2fec0010016002400a8003000e004c002840908160da41b58381095a12bc00d801d004e00dc01c803f04b20a0413285f3024604941c183850bee17e42fd856100d6022404e80a900e6023405180ab008e0124027805100a6015402b805900b6017402f806100ea01dc03c807b00fa01fc0478097014a029c2d1853307ee0fa41fa85a704f617f42a1859f0b3a0e5412b8457078e0eac2a2854704f218042a083f307de16142ff826b0aa204a412f4601804617cc091838304c215722ffc001001610241b6801904aa14fa2fec0010016000c00380050812102c1b6838d070200bc01e85f707860e3c1e083bf0bfa0f242ff83a90c0215141f583930c061824303827f0c0a165c1da82710ae5181e0038013000a00441c084ad0bf6181c30584d1085616542a9826b0252097a305c001000a0da41c583810be6048c1c283750a9615ac21a8127023a09b2304c0010016001c0098409081e12b401582690ad1181e1b6838d005e09c42ba4605800a0e0401e827f0b31180e01b85fb04f2160a300c0010006003c002836906d60e0401680370be6048c1c283750bf217ec20985470b0e09e42c2826f08f211ec240856d06e6152a2ffc0010016000c0038013000a1024205840f06d20dac1c68381098a00a401b85f302460e142fb85f90bf6164c133856507d60e642a285510a8e097c13c8585025209aa2fec0010016001c0098005081610341b584af004600fc14085f3024604941c1838506ea15642d0845b0756155c130855a8bf70004005800700260014205840d06d60e042578023004e00fc14082650be6048c0928383070a0dd42fc840307ca15840358089013a01cc04680a300a2014c03c80970ab2116c2ab8389079609841d2859f071e156a2fcc0010016000c204840b0bee0dfc1be85448bef00240038013000a0e0425684af004e00fc14082650be6048c1c18385009602b403980b500d601c405985f50ac615841f483910b460f942cf83bd0b3517d60048007002612b425784070806168a2f9c121023d) (q (ReplayFast.packedGroup 5 0x8ec1b18367058614f4162460f8002002c20682a10c06057c0b2816b0c1e075c0e686070c1a0c3c14a81b905ea0c140bd81a3030a06640c7460f8002002c001800700260014204840b06d20dac1b68381095a131400d801d004e00dc14382b502aa096413285f302460e0c1c283750bee17e42fd85fd07f60fe42fa805f010201cc046806300ca019c034806b00da0214045855f07120e1c2a2854704f218042ac840107fa0f1c1ff85430b0a095c2a084810a960dec1d68593074e182415e860b03c207ac0fa83330c1e0a2c16e86110c26185415f8355069a08641088209067a0cd415c81f7094607b419082ac8c2b00040058003000e004c002840908160da41b5838d070212b4262801b003a009c01b82b504b209942f9812307060e141ba85f70bf217ec2fe83f90bea017c0408073011a018c032806700d201ac03680850116157c1c483870a8a151c13c86010ab210041fe83c707fe150c2c282570a8212042a5837b075a164c1d38609057a182c114834f0436084c105833703f207bc27184e1055a0aa419181d90635184e000800b081a0a843068311052a06ec17b830702fa06940c3819b03211846000800b0006003c002840b0702009c13285f302460e0c1c285f90bfa17d402f807300d6157c1c3860302be05940b682ed02ce0a440b0842305c60a32307c0010016000c0038013000a1024205836906d60e0425684c5003600740138037056a096413285f302460e0c1c283750bee17e42fd85fd07f217d402f808100e60234031806500ce01a4035806d010a022c2af8389070e15142a382790c02156420083fd078e0ffc2a1858504ae1504240854b06f60eb42c983a70c120af43058229069e086c109849f09160ae4156833f06420cd40fb81ec8c0f001c009838d095a0ad42fe83fb07f2182415e860b0632181c15481eb094213840fa82b9057e0ccc1aa833d069a0864108460b801200540038013095e0114128823d046e17ec117835d046a0b041b1852f05851816000800b000e004c206840f05420ad4301815f02ca05ac103833303ea07ac0f081d7039a07140de8309034e06740c9818902fe183414a82f50c0a05ec15d81850986063c152819903460c140dc830f0c0e182a306c0010016004c00280110812102c207836b06da0e0400b801b003a009401382870542094c12c82650be6048c0928383070a0dd422c85f90bfa17d402f807300c601a4035855f04c60e24300855907fa150c12b84b1096a11cc2138429054a0a14146831102a606ec16d830702b20694171819b02c206440b3818702da05f40b9817502f605bc0c28169031e058c0cc82e505fe) (ReplayFast.packedGroup 3 0x2c001800700260014008840908161034207836906d60db41c084c5002e006c00e8027005200dc14382a102aa094c12c82650be6048c1c1838506ea17dc2fc85fb0bfa0fe42fa805f010201cc046806300ca019c034806b00da022c2af8389070e15142a382790c02156420083fd078e0ffc2a1858504ae12042a5837b075a164c133860302be05940b585ff054a183c30683110c260a540dd82ed0c220bd4183829102b20b740bd82db051606140a9848308a6063c142819908420bfc2d7829d019a117c06b80b90b5517fe0038013095e1814303823509de17fc160835b044d181e0048015008a09442fd85fd080e))) (q (ReplayFast.packedGroup 2 0x11642fe828307f617d402f807300d218042ac84f5078e18142ff82a50c1e17dc0e681d703c2182c15f84dd09d608441a2820905760cd427481f70bda0c9c07382b101d212fc06e85ea8c17001c00984ad095e182415e8605041e085c1a5860b0c0e08d41a9835506b60d34160821909e20d1415d45f78002) (q (ReplayFast.packedGroup 1 0xaf430382350be608641a68227045a0d6c11982c10a5e14ec16182c506ce0d822f9c00100160014008840f06d6010415a85f3024604941c1838506ea) (ReplayFast.packedGroup 0 0x48015000e004c25684af008a17ec2fe84070c12))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x4002000040002001000040002000090040000020400810002000260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4002000040002001000040002000090040000020400810002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x6e4241830f03960c640ea82a903be122419285af0562037c24980e901b6175230cc007002612b430b82270bfe0d1415e834d0431185e0048015000e004c25784fd0a0201143008235045a0d6c11982c10a5e14ec16182c506ce0d8230ac0010016000c007801108120db41c68415082e005c00e801f004e0a1c147825304b20994303828502a60b6c0ac8613083e124421186030522073418d82f103ae0aa417481e102c20c9c0ae82b105be124c14584830912175406d80fd01d2040c06f80e101e216c42ef85dd04b612a42dc46138002002c001800f0022102c1b6838d082a005c006828f04a60a342d482e505c602dc07582df02c2035c081828b05d2033407b848302de16cc17c844502fe16bc0c4848903260aa40ce831b034e0c440dd81b08c1b001c00984ad095e180411a8607099a13bc15e82c106b6089c304834d0431181e0008009002a000c0038013000a00441b4838107aa0f5c1e884ad095e13f42808027056a09942f9812307060dd430381c903a607740f381f1065e080c27585250a36134426d82c3057a152c15d807704820d04046823f042a02241b083490ac608cc1fd82bf06a208ac1ac823105820d7c29d83650589181e000800b0006003c206840f082a0a3c2fe815f05ce05b40b9817b030a063c0cc81a3035a06dc0e0830d03720a940d78473034a0a540cd82f70322061c0be46098002002c0048003001e004c00280110812102c207836b06da0e3420a83d507a6005c143828f056a094c2f98123024a0e0c1ba84590c0208d4307855909ea182c15d8609068a11ac2368207066607d40f581e103ae07340e28603037a0a340d981a9033e06540c581810c0e12c423984270bf216f415282850376034407681530362035c08182db034e02ec07a8159033a16cc171819302c20624174817f02de05dc0ba817102fa0bac0c3816303220b940cd82df034a0a2c0d78445037216bc187848906320aa2305c0010016000c007800700261024206840f082a0a1c14785fd02be0b9c0b684c309820a9414a831305ee06f40be81b3030e06a40c8819f033606540d2818b035e06040dc82fb061e05c417581630c161044306828505b6054a305c0010016000c00780110812102c1b6838d082a005c0068287051e094c14682e50c160a142d48153016e03ac16d80d70206056416f80cd01ee0b8c14585b302c2120c22282e90b5e05bc24482f9055205fc18d81890622064c0dd819d0362069a305c00100160024001800f000a0044204836d071a105420b838107aa0f5c013802f050e0a3c15a815504ca17cc09183830bfa057c17384490c220aa418c831b03ae0c440f081bb03d606c40fa81a706660674103833d0326083c0c4821702fe0d2c17c835302de0bbc174829102c2110c17182dd0516120c3058271093e137c15c82bf07f20f141db85970ac6029c05580a88c23004400b82530be6049422c84bd098e16fc2f580e301d20372307c001001200540018007002600141b4838107aa0f5c1e884ad09fa009c13285f302460e0c1ba80790126023405180890136027c2b1854b07f61652306c003001e00441b6838d082a105c00b828f04a617cc09284590846180c148831b05e20aa417484bd098e05840ae82df0516120c24485d501b603a406f80e30b5e111c2df460b802600441b6801704a617cc09284590b5e037c07a80e90206036c07685d5099216fa304c0010016000c007801300221024205840f06da0e3420a8417002e0a1c14782b504a617cc09284590c0208d415d8345040e0ccc0fa81eb03c2075c0e681c5037a06cc0d4819f032a062c0c08603051a181c2598473084e17e415282850376054c0d882db034e05640ce82e3032605840c482e902fe05bc0bb817502e20bc40be82eb0522061c0b1819105ca066c16f81a5051606bc24184450372171418780d9063203a415480df091216ba303c0010016000c007801300221024206836d071a105420b8017050e0a3c12985fd02be0b9c0b6829505ee0bec0be8171030e0bac0c8816303360b9430284b708de0a140a982db02b20b7c171828b02c2120c174816f05e20be4148817f088a06240c9819d034e06c40dd81c306320aa424485d50b5e036c07480de8c0b000400580090006001c0098011081e0f5c1e984c5002e003412985f3024604941c18459054a17a418880c9022e06ec06b811b0362034408783010b5211242de8463053a0f2c1d2855c8c0700040058003001e10342078415082e0a3c2fe815f05ce108c214847105220a5415282ef06220be40dd817f036206240d3819d03251806004801509fa1404022825104760d8c1b382c30a7a0b122ffc009002a001c00984af09fa1404022852d0a7213cc26782c3058a0b0415d8367068a0d8410c8233043e0d6411245fd8002002c204840b050e05540ab815b05c2056414682db0822054c14245fb800e004c25684af04420d3c11382bd06b613cc16045f98002002c0038013081e12b425782b50982132c276847305760af416082a506b60c4411381cd069a075c10c81e1068a07ac103833303e917de000800b000e004c204840f095a00ac13485668beb000400480150006001c009800500220da41c083d507ae0f4425684fd004e09942f9812307060dd4033806b00de152c2b184d107f616522f9c121023d) (ReplayFast.packedGroup 6 0x90c123854b0ab2158c1da84f505060afc2f585ed01ba03a4073460b8002002c001800f08161054147860306220a340dd82e3036205840d382e9033a05bc0c982f9031205fa30ac00100160024001800f000a1024205836906d60db41c68415082e0e041ea83d707a60f4400b801f004e0a1c14782b502aa094c13285f302460e0c1ba85fd02be0b9c30b861505520c6418d81d70c060c440f0828d037607ac19381b103ea069c199819d040e064c1078189042e05fc1a582f9044a0d4c0b782ef06b20ba4148823302c208e4171815905ba0b6c1458153050a108430682410486091c2a585590abe0ed41e3825b057e0ac42d684e9097e182a306c009002a13f4280823f06ca0d84162853d05851856004800300220f4400b82530be6048c09284590c0e12f426386150bd6035406e80f301ae03a408180c101c603ec2e185c108da171230ac009000600441e8801704a617cc091812508b2181c27b84f90b82034407180d701d2030406c85c30b89182e008801704a617cc091812508b2181c06f80f501d2040c06e80ed0bd613dc2e045f78002002c00480150006003c003801300221024205836d071a105420b84af09fa140400b8287051e0ad40aa82530be6048c09284590bfa057c1738607057618641a18207042e0ccc10e81f5044607ac0f081d7039a0c64301831105520a340dd81b1034e0c040ce8193031205fc17c816f05de0ba4148816105c6056416e82db0516054c2418489050a183c06680df01ea035c07481030182032406c80ed0bee14b429c84f30a2e0b0c16282c10b8a0d5c23682310b7a0d7c22f8365048a182a2fbc009002a000c003801300220f4425684c509fa140400b82530be6048c09284590c0e0af42e185e906961714297853b044a11b416182c5045616f4118845f06be182c12283648beb000400580090006003c003801300221024205840d06da0e3420a841707a212b42578287051e0ad42f98123024a1164303861709861334277846f08e211cc15d82bd05820a1414682950c32054c10382db066605640fa82e303d605840f082e903ae05bc0e682f9038a05fc0de81890366064c0d4819d033e069c0ca81b1031606ec0c081c305f6072c18c817105e2075415482eb0522077c0b181e905ca07cc16f83310516081424184890686085c1a5822506a60d64119860f019a037c2fa80d701d211b406080d90b861712307c00f06da005c12985af084a16c22fac00100120054001800500220da41c083d507a213f400b82530be6048c092837508b2181c06680df01ea035c07481030182036407685c30b8a170429184e705860afc1b083b5047e09042a545fb8002002c0048003000e004c002836b07aa0f4c15a85f3024604941c183750c0208d411782290bf6086c30381270bea183c13680730ab20474029805709ea0f1c2fb86150976130c15d834704120cd40fb81ed03c607640e7860c8c2b000400580150006003c003801300221024205840f06da0e3420a8417095a005c143828f056a094c2f9812508b2180411a8617044e0a9430a8519057a0d3410c821104120cd40fb81ed03c607640e78313037a06cc0d4819f032a062c0c086130962130421384290bf20aec142828d037618640a981b1040e0b6c0d3833302b206740fa82e3032607ac0b0818903c20ba40bf81d702de05dc0ba817105e205f41758291030e058c0c882e503360b7c0d28301051606bc3058483088a06e4231830f0b7a0c6407682a90206122407a85ae8c2700040058009002a000c0078005002210341c6841507020f541eb84fd0a02005c00f802700820a3c15a825304ca17cc0918125070611642fe815f05ce05b414a82f705f605f40b8818705d606440b1819b034a06bc0dc830f039607540ef81e903e60cc41028613057618641a182070676085c199834b03ea08940f5832504560784158823103ae073418c86030622181415481bb0a5e14ec0d882c3058a0c041af83650c16091c23184610abe158c2de839f04b60a0c07682b90206129c25084a501fe178a309c0010016000c00780110812102c1b6838d082a105c00b8287051e055412985f3024a11642fe815f05ce181c30984490822184414682a906360c440dd81b1034e0c040ce8193031205fc17c816f05de0ba4148816108860b8c16e828b0906182c23185bd01a203b406b8103018e03d42e9848f0b5d182e004800307ae0f4c2f9812307060a741e583a50ab9184e000800b0006003c008840906da0e3420a8417002e0a1c14782530be6049422c8607050a054c16d81590c26108c301829106360bc415482e90c2212f42638161088e17ac0ae80dd05be03a414580df090612242d74615800e004c25682b50c0e185c11386150576133c15e834d04320844104833503ee07b40f181d9039e182a30ac0010016000c00780070026102c20a84ad051e0ad43008235045e08a42fd821b0c0e185c113834704120cd40fb81ed03c607640e78619040e0ccc0fa81eb03c2075c0e6860306220a340dd81b1034e06740c9818902fe05dc0b882eb02c6185426584ed057a18241a682188c2b00040058003001e0044204840d06da0e3420a8417002e0a1c147815504a617f40af82e702da181c14a82f705f218540be816f05de061c174829103220584221819b05c6069416e81af0516)) (q (ReplayFast.packedGroup 4 0x180c30581bd051a0a940d9846f03520a140cf8153032a0b6c0c582df03020b9417d816302e20baa300c0010016000c00780110812102c1b68415050e0a3c30082350c0e114c1458427085217e4142828d0376054c0d882db034e0b7c0ce82e50326058c0c482eb02fe05dc0b846078002002c001800f000e004c00884090816103c1b6838d082a105c00b8287051e0ad412985f30246049422c8601046a181c2fd826b0252097c2fa82a50bfa12c425984c1084e10a42fc82bb050a0a340dd861902a606c410382db034e0ccc0ac819d03ea0b8c0c981eb02c206240f082e902fe075c0b7817702ea05c4178817d05d60a440c3816303220b940cd82df034a0a2c0d7848303720c3c18c82a90912183c06f80f501d2040c06c80ed0b8a11b42de45fd8002002c0048003001e001c009800500221024206836906d60db41c6841507020f541eb83d307a212b4257802700820a1c14782b502aa09942f98123024a0e0c1ba84590bfa057c173816d0c0e185c113829505ee05f40c38191033606940d781b9061e072c0ea81df03d207cc19882050bee133c27882bd05820d3410c821104120cd40fb81ed03c6076430a8483090e121414582dd0c16073418d81d70552078426381eb03ea0ccc103820f042e0d2c112835306b208cc11c860d0482) (q (ReplayFast.packedGroup 2 0xf541e884ad095e0ad42f9812306ea185c30384dd08aa047413681270c0207340eb81e103d607d41998207041e17fc30c8217057a0aec1a584f1044a0d4c1608359057e08cc1da82390c1a09042a546018002002c001800f00221024205840d081e0db420a8287051e0554303845305160b743008295038a) (ReplayFast.packedGroup 0 0x2002400180070026001400883690702))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x4002000040002001000040002000090040000020800810002000260 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4002000040002001000040002000090040000020800810002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (ReplayFast.packedGroup 5 0x141c00b8027005200dc020825304ca17cc0918383070a0dd42fb85fb0bf20a0c1fd83f90bea017c04080a100e60234051806500ce01a4035806d011602442fe855f07120e1c2ab85450ab2151c20083c707fe09e42c284810a960dec1d6859304ce072c18b830f05520a9427384b70bda173c080810301dd17f6000800b0006102420585f706fe0df42a245f98002002400a8003001e001c009800506d20dac1c084ad095e14d40168037007200fc14085f302460e0c1c283750bf617e40358089013a02a4039808d014602ac0238049009e0144029805500ae016402d805d00be018403a807700f201ec03e807f011e025c05280a70b460fdc1f483f50b4e09ec2fe8559078e17fc30083ab075216741e183910782180c20985470b0e09e4137858508f211ec240856d06e6152a301c0010016000c00280110812102c1b4838b06da0e341c0802f0be617dc2a283eb0726180c136825f024e154c21586050c0e182c2b582710ae9182e000800b000e004c204840f095a00ac13485688c13000400580070026103c15a820d0682081415d8331098607cc15281e9061e077c0ea81ca8c0f00141c0803d04fe1662302c0370bf609e42c146038002001c009800500220da41b6838d070212b4017803d0be6048c1c283750bf60474094843504d6152c268859504fe165c13885728c0300040058003000e004c204840b081e0dac1c684c5003a00a412c85f302460e0c2fb86010c0615141cb83ed07d6150c1e4859304ce1592301c0010006003c0038013000a0da41b58381098a007401b82590be6048c1c183850bf6104c1be85470a860e8c13c858507820f2413585870b2604a41cc825f0aa11806000800b00060014204840b06d20dac1b683810032006c01b85f302460e142fb85fb06e20e5412b85410a8a0fcc1f7854704f21614135812904be154412a853e8bff008c2f98123070609841d2855c8bfb00040058015001e001c009840b081a12bc2838023007e0a042f98123024a0e0c22b85570b3e09841d2838f0ab517ee000800b002a003c0038013000a102c206836b095e141c011803f050217cc0918383070a0dd420183e50bf201ac044809d00e60234051805100a601e404b85590aae0e241e58261074a167c1c7855a8bf300040058003000a10242058381004e09942f9812307060e142fb85630ac20e1c1be85448bef00040058009002a003c0038013000a102c206836b070212b42578507004e09942f9812307060e141ba804b013202b403980a3016a01a40358091016617d42b183e90712168c2ab83e50ab117d60048007002612b425784070806168a2f9c121023d) (q (ReplayFast.packedGroup 4 0x17c039806b0bfa157c1c3829105da17dc0dc81af034a066c0c8818702fa05d417b82ef052a059c2138161050a0b8c0a9815905b517de000800b00120054001800f000e004c00280110812102c206836906d60e341c084ad095e131428385290a6a147c289801b003a009c01b82b5057a0b04022825904ca17cc0918383070a0dd42fb85fb058617e420383fb07f217d4162805f010202841b38073011a028c1b0806300ca019c034806b00da0214045809104660d64112834b042e083c103833303ea07ac2fe855f07120e1c2ab85450ab2151c20083c707fe0ff413c85430b0a095c2a084810a960dec1d68593074e07040e481d303ba079c0f8832f0406182410a834906a20afc26e84eb0bfe138c27082ad05520c7c0ea83168bff00040058009002a003c0038013000a0044205840d06d60e0425684af0a0e14a429a851f0a26009c02082b5057a0b0402282650be6048c0928383070a0dd422c85fb058617e4141840707f617d4162805f01420d9c03980a306c201a4035809104660d64112834b042e083c103833303ea17f42af83890aae156427a83c70bfe07540ef81e9064a07cc1588331040a0d0c15d84e9097e17b42f580e701d203722ffc00100160054001800f000e004c002840908161034207836906d60e341c084af098a) (ReplayFast.packedGroup 1 0x10016000c00780050812102c206838108d2119c0138287051a05540ab82e102be059413285f302460e0c1c285f90bea)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x4002000080002001000040002000090040000020400800002000260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4002000080002001000040002000090040000020400800002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x18465001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x80000000000000000000000000000000800000000000000 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000000000000000000000000000800000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xa3c2fd815f05ce06c418381a705420674234819305220624177817f05f117e60048015000e004c25684af0a0601142ff8235043e0d3411282bd0a7213cc16282c106ce17e2307c009002a001c00984af0a0601142ff8235045a0d6c11982c106c214ec1b382c48c0700240018005071a0e041ed83dd004e09942f9812307060e140e281cd03ae07840f581f503fa180c103833b03fe07dc0f681e303b20c6c15484a105720fe41cf85610b1e02c405a80ae8c07002400a8007002612b42578503008a17fc11a85fd05820d6c1138603057a14e426782c505760d9c1a28219043e17e411246038002002c0038013081e180c1a6831304320a941a284c305751846000800b0006003c205841908360a3c2fd815f05ce05bc17782e90522058421182e30519180e0048003000e004c1c683db095e17fc11a81cf03b2078c0f681f703fe081c10785fd042e0b041a5835b044a089c1ac834d046608641b08211047e082419e824d040207e40f781e503b60c7415484a105720fe41cf83c30b191806000800b00120054001800f000e004c00280110812102c206840f06da0e3420c841d07020f6c1ee84ad095e140c013802f050e0a3c0aa82650be6048c0928383070a17ec0af82e702da17fc11a853d0a5e14b42948523058a0b0415e82a106b6089c1a682190422082410081f903de07940ed81d10c020a34301842708de0a5415282f7062a05f40df8187061606440d4819b033e06940ca8307031606ec0c0831105f6184430782710c0e0a2c16e82e302c20ba40b782f902fe06240c9819d034e0c240de8313039e0c740ec82a903c612840f681f703fe0cf415c83f9073e15842c780b1016a02ba303c009000600141c6838107b60f7401382650be6048c1c183850912127c154831b03b2078c0f681f703fe0cf415c83f9073e15842c780b1016a02ba307c0010016000c007801108120db420c841b002e0a1c147815504a617cc09284590c1e0a442d982f10176042417480d7021a058406680d3020a0b8c2e282dd0c0e0a2c22585ae8c2300040058003001e0014008840906da10641c08287051e05542f9845309ba1154145811d05ba09b4171812702c20ba40b782f902fe06240c9819d034e0c240de8313039e07640f181ed03ee07fc103820f042e0d2c112835306b20afc11983fb078a0edc1da82390b32093c1b2460f8002002c001800f000a0044204836d071a10641c08017004e0a1c147815504a609942f98123024a0e0c1c284590c16149c30682a906360c740ec831303c606f40f6830903ee069c18081ff033a081c0c9820f0312085c0bf834b05f208941a9816f06b20ba4119816104720b8c1b282dd048e0a2c30480cd01be03d406b80e90206030406c80ed0b8a181c22685bf0b7a13a423182bf053a0fec1c485628c1b002c008838d002e094c2f9812508b2131c25e85eb01ba03a407180e50b7e11dc2e7460b8002002c001800f000e004c204836d08321314143828f02aa0aec2f483450192081c06b81ff019a07dc30481ed0516078c16e81d905c6073c0b0831305d206f40b7830905f2069c0bf819d03260622301c0010016000c007800700260044204840f06da0e3420c841b050e0a3c2f9812508b217fc11a828502a60b6c0ac82e302c20ba40b7817502fa061c0c8819b034a0c1c0dd86030966130423985f705760a940de834506220c2410381a703fe06740fb819303da06240f1817f03b205dc18d817105e20aa4175829102c60b9416f828b08a612242e2860901b203a406f46038002002c001800f00260044206840f06da0e3420c841b051e17cc0928459052a0be40bf8189032606740d38309037a071430182bb068a081c0ff81f703da078c0ec81cf0636071c18982a9037e0a9418584b7097606a40cf81950316060417d817105e20bac148816305ca0b7c145845309121814135812904be182406680df01ae03a406080d90c0e1712304c00f06da005c12985af084a16c2303c005002210bc2e1460586da005c12985f3024e175413680db023a03a422280df0b5d180e000800b000e004c008840f071a00342f9812508b2149c26182a50b520c4c05b831d01ae0aa406a84c7097a17aa300c0010016000c007800700260044204840d081e0db41c684190836131400b8021050e0a3c12985f3024a11642fd815f05ce108c214847108220a4414a82a5050a0bbc18a815305f206fc16d817f061606240d48193033e06740ca81a703160c240c081bd05f60c4c17881cf063a0ba40ec82a902c2078c0ae81ed05be07dc14581ff08a6122410383450576149c26384bd0bd6035406e80f301ae03a408180bf01be038c07d85af0b8216fc2e28463089e09742dd45ff8012005427f8503008a094411d836306ce0b0c29e82c48bfb002400a8007002612b427f8503008a14bc29d84f109e60b0c16282bb057a0d9c1a28361043208cc1a6822d044d17ee000800b0812102c143815502ae056c1708159051a0b6c2088153050917e60048015000e004c25684ff06b60d641138233069a0d8415e852d058517de000800b000e004c20784ad095e130426584ed08e60aec15e82c1054a0d6c1898227039e0d340ec821903c60d140f6820703fe07da2fac015001e00442f9812508b2034407180d701d202ec06c85b30a1217122f9c121023d) (q (ReplayFast.packedGroup 6 0x5fc23481890542064c18481a70339182e0048015000e004c008836d071a12b425784c509fe005c01082530be6048c09284590c020b0c30782270bf208641088209040207e4309860b0c3206ec30281bd0516071430382df0552186c0e781d903c607b419481f703fe081c10785fd068a085c16082bb09b6133c25e84c7057a0d2c112835904660d8411f82490c3a17ac06a80dd01e6035c0748103017e038c07d85c10b7e11b4231825d0b7611342e2461b8002002c001800f0816103c20c841b083a0a3c0e38313037e0a940da847103560a340d082e5032e058c0c682eb030605c417e82fb05e60604148818b08d20654150819f061606a2305c0010016102414385ff046a109c2fb8285037a054c30c815905b51816000800b00120054003801300221024207836d071a12b425784c509fe005c010828704a617cc09284590c020b0c30782270bf208641088209040207e43018615050a054c16d81590c3206f40e281cd03ae07840f581f503fa081430382a90c0a0aec26d84cf09e2130c25e84c7057a0b041528313039e07640f181ed065207dc0ff8207041e085c1a5822506b208cc1b0823f049218742f580d501ba035c07480bf01be038c2d785c10b7e111c231825d0b751816000800b00120054001800f000e004c00280110816103c1c68419083610741c084ad095e13fc281801700760a3c02282530c020b0c30782270bf2086430183450686081c10b81ff03ee07b40f181d9039e071c18981bf054a12dc25c84bb099a13bc23882bd05820a341a582e3044a0d4c0b0835905d208cc1b0823f06ce093c162853505420c2c0d4819f032a062c0c082fb05e20a4430480f5020603bc2e7827d09ce0afc1fd83b70b2e1664268847f0c09181e000800b001200540038013081e13fc30082c30c1e089c2fc82190422082410081f903de07940ed831d06360c4c0ec82a503c6130c0f682bb03ee0d1410381fe8c3306cc30c81a905f6067c0c0819503151856000800b00120054001800f000e004c00280110816103c1c68419083610741c084ad095e13fc281801f004a009c147804504ca17cc0918383070a17ec0af82e70c020b0c30782270bf208641088209040207e40f781e503b6180c208846f051a0a9418881cd03ae07840f581f503fa081430a82a10c0e07640f181ed065207dc0ff8207067a083c2fe8345042e0b0415d84db099e0af41a5822506a60d641198361047e0d9c1238249058a187430682a9063a0c4c0de8309034e0c040ce8193031205fc17c82ef0522108430480cd0222035c08d80bd0232182c2b08563073e096c131838905720a74298845d0b69182e020860305060fec15f84e90bd91876000800900060dac1c583db07b217cc091812509ea13ec2bd82b08c0f002400a8003001e001c009838d0832106c25784ff051e17ec0af82e70c020b0c30782270bf2086430181cf06360c4c15481bd0612069c180819d032606240bf82f905de0a4430480df01ea03a408180d901da181c15d8343042e0874111861d0582182c28d861a8c3b002400a8007002600141c084ad09fe140c01382650be6048c0928383070a1804161860f0a7613cc16282bd069608941a9822b04620d7c1b28245048e1874231829d07120f2c1d2855f06e2156a30ec00500220e0400b802704a609942f98123024a0e0c1c284590b7a170422f84e7053a0afc1c483fb0ac5186e0048015000e004c25684ff0a06011430082c30c1e089c2fc82190c060d5c118835f0c360af4305834b0a760894162835906ce0d84119461b80120054009800500220e0427f8503002e009c022825304ca17cc091812507060e1422c8601058614e428b82c50b8a0d9c1b2846d06c2091c2de85c10466117c2738359053a0d441c482bf07f6158a303c011002e094c2f98123024a116430184db098e183427b85c08c2b002c0048015001e001c009801106da0e3425684af09fe140c00b804504a617cc09284590c020b0c30185090a6a147c2898505058a0b0415e836706c208cc1ac82250696085c1078343040e0aec0ff84db03ee17140f680d903c603a40ec80df01ca0c6c2d782a908ea12f426385ce8c0700040058009002a1024206840f06da13fc017828702aa1804161860f044e17e410c821104e2180c30a81bd052a06cc30981a90376067c0ca818b03020bec30c815905ba0b6c14581530c0e0a14188846f05491866000800b0006003c205841908361074147861105f205fc0c48193033a069c18482a108ce11a4146829105c60bc417481608c03004429286008c2b00040058003001e001c009840908160db420c841b083a12bc143828f0bfe08d426084ed084e10a42fb82bb05820a1414681bd06b6054c0d9822705b606a42fc819f043206541a2818b030205e430a828b05be0b940b182eb02e20bcc0bb829102fe11a40c482a103260c240d3819c8c2b0e3430b8489093e0aa430a83190572075c19d81e103fa07d40f546178002002c204840d081e0a1c0e181bb0c260a542398427054a0a14187815303720b6c0d78159034a18440cd81750322061c0be46138006003c20c828f0bf6057c173816d05ee184c0be81a5030e066c0c846158012000c002838107b60f7401382650be6048c1c1838507f20e7c2b0858f016202d405746138006003c20c841b083a) (ReplayFast.packedGroup 5 0x40058009002a000c007800700260044204840d081e0db41c68419095a12bc27f8287051e05542fd815f05ce05b430082c30c1e089c2fc82190422082410081f90c061844213846f052a0a9417b861302fa06ec0c383110322066c2f9861505160b7430c81bd0c0e0c4c15481cf03b2078c0f6832903ee07fc103820f0bfa0d1410b82c10576136c267860d057a18741a58249044a08fc1ac8361046517ce000800b001200540038013000a0044204840d081e0db41c084ad095e13fc14381550be61804161860f044e17e410c8611084e11bc14a82a508a6137422a828b023a0b741368619024e06f418981cf03b2078c0f681f703fe081c10785fd068a085c16082bb099e0af41a5822506a60d6415f823307f60f141db83b506c21664127823e8c2300040058009002a001c009800500221024206836d070212b425784ff050e17cc30082c30c1e089c2fc8219050a054c16d81590c2205d40be81870322066c0d2861708a6137422a828b023a0b7c13681270bfe0a5430c81bd0c36073c0ec81e303da07dc0ff8207041e17f41a2821705820aec26782bd069608941a98359057e08cc1fd83c5076e0ed41b08599049e08fa2ffc0010016000c00780070026102c2078419095a12bc14785ff046a130426584ed08e610a42fb82bb057a0b04152828d037a17d417281a702c60674175819302e206240bf81768c2f00040058009002a000c007800700260014008840b081a103c1b68419083610741c084ad095e13fc00b8027051e094c13285f3024604941c1838508b217fc11a8617039607540ef81e903e607ec10186010586183c301860b052a12c425984c1099613b423984290bee0aec15e82c1054a0a340de834105c606cc10a816103520d24174819f044606541ab818b046206041af81790c0a0bac0b182e505be0a2c30f84eb0bea069c180819d032606240bf817705e20a442348609054203d41838103037603b418885bd039a118c0eb829d03c20e240f581f503fa08141a18217069608941a98359057e08cc1fd83610ac6091c11f45f580120054001800f083a13fc28180450c020b0c0d8830903760a841888535039a0b140eb836703c20d840f5823303ea0d640fe8225040a0d2c10b83428c3f002400a8003001e0014008836d08360e042818017003e009c12982650be6048c0928383070a1164301861f0c1216c414885f504b60bc42de817708da118c0bf85c50312034c0c980d7033a02ec18185b3053a14d41c482c50abe091c1b2461f8022005c12985f30246049422c80df01ea03a408180d901da171423685bc8c0b000c007841b083a05c417981770522)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x4002000000002001000140002000090080000020000810002000260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4002000000002001000140002000090080000020000810002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x6d2)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x2220 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0x140c0228611046a0d6c2ff82c106ce14ec16245f38002002c0038013000a10341c68381095e005c013803504a609942f9812307060e14306817502fa061c0c8819b034a184411a84f109820b0414a835b0c120be411381bb02fe17f41888189041207340c9820103ae06740fc81e1034e07bc0f581e503ea076c0fe8615055212f426386070c1e09dc1c783910ba215842af84870712049c2fa85f704da10ec08e460f800a0e04017860f0c2609c425084e10c2e182c107821706960d4c15f83fb078a0edc2cb46178012000c1ed83dd07f20e7c2c74613871a005c12986130ba1185600480150006003c20e84ff0a06011418d831d03b20c4c0f181bd03da0c240fb82a103fe14a429a820705860b141078367042e0d8411986028c270024001838d07b60f7400b802904a612f426386070b9e1254133861305660cac19681ff064e0cf415884a505720fe41cf85908c27002400183dd07b20f342bf46118012005427f8503008a094411d836306ce0b0c29e82c48c1f0004004800306d60e2c1ed80310be6048c1e382730af91836000800b0006003c008840908160db420c841b09060a1c145828f02aa0b740ad815f05ce05bc17782e90522058421182e30519182e000800900060dac1c5838d07b60f6400b8253040e0cec0ff82b903ee07b419381e303b20c6c15484bd098e128430385d1094a15e415846098002002c001800f002210241b6841908361074241828705160a3c0aa82dd02b6057c17381b1060e069c150819d08d2064c148818905de05fc17c4607800a0044228842d09a6005c12985f302460494072811301d2046c06e81150bd613dc2e04605800e004c25684af043e0d3411282bd06b213cc1604603800e004c25684af099e13c415e82c106960d6411246018012005427f850304720d841b282c30a7a0b122ffc009002a001c00984af09fe08b41ad823305820d8429782c28bfb001c00984ad04220d1c10c82bb069a133c15e45fb8002002c0038013081e12b426084cb08e60aec15e82a5069a0c4c10c81cf068a076410381e303fe07dc0f645f9801200540038013095e13fc28185290a6a147c16182c505820d941ab835f046117de000800b00120054001800f000e004c0028011081610341b5841d070212b425784ff09a6007412c85f3024604941c1838506ea0fec2ca854b00ce01dc04d8073011a028c02880870126150c1fe855908b6155a2fac0010016000c007800700260014205840d06d610741c084af003a009c12c82650be6048c0928383070a0dd4037807f013e01cc04680a300a2021c04480930a8615841fe855908b6155a2f9c121023d) (ReplayFast.packedGroup 4 0xc4c10381cf03fe07640fb81ed03c517ce30882270442086c12382490496093412785f28c2b00040058009002a000c00780070026103420e84af09fe140c022860d0bf60a5417c817f0312064c0ce81a7068a0d0c103821703fe0d2c0fb822503da078c0ec81cf062606f418482a10a5214d428f82c3058a0b041b3835906c208ca2fdc0010016000c00780110812102c1b6841908361074241828705160a3c3088227084e10a42fd8285051a06f40a981b305b606a416f819f05ca06540b1818b05d606040b8817902ee0bcc0bf8291031211a40c982a1033a0c240d345fd8002002c001800f00221024205836d0832106c20e8483050e0a2c147815505ba18340ba817d030e06440cd81a503620c1c0d382a1033a119c2348193051a0a440c482e302fe05840bb82f105d11826000800b0006003c003801300221024205840d06da106420d841d09060a1c145828f098611bc238847305760a141468295068a054c10382db03fe0b7c0fb82e503da058c0f182eb03b205c40e782fb038e06040df818b036a06540d5819f034206a40cb830b031a0a840c1846905fa0bcc14845ff8002002c00480150006003c0038013081a103c20e860d0a26133426582a1054a0a5418982f9037a05fc1848189034e06740c94611801200540038013095e)) (q (ReplayFast.packedGroup 2 0xd840f1823303da18140fb821903fe0d14103460d800e004c25682bd0002002c001800f081a103c20e860d0c22089c2fe81bb0bf60a5417c817f0312064c0ce81a7069a086430482a5062207340eb81e103d607d40fe8205041a08541a482230c2a0aec2f9823f0c0217e411982a10c060c2410b81bd041e) (ReplayFast.packedGroup 1 0x2400a8007002613fc28180450c22089c306852d0a72133c2ff82c3058a0aec0e7836703b2)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x2000000002001000240002000090080000020000810002001260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000002001000240002000090080000020000810002001260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x6d2)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x2220 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x17f40cf8195031606040bc82f305d6058c1728603074a0ec41dd83a904ba0a742a9846304aa14fc13785710bee150c12b854104ea17ec06b80d10b7a114c14582dd05be0b8c16d816102a60ba414282f1084e0bec14a45fb80120054001800f000e004c262849b093a14dc2908027007e0a0413285f904be030c06280cb0b9617c42e445f7802a003c28883c307821622301c00100160014204836d070200642fc825f0aaa153c1d782550a7d17e6000800b00120054001800f000e004c00280110812102c1b4836b06da0e0425684af0936126429585370a42145400c801b004e00bc01e803f050e0a3415e82c102aa055c170815f050209942f9812307060e141ba811d0252115413585f9086610c421b843d04aa157c0358089013a02a41238073011a028c05580470092012c028805300aa017402f806100ee01e403f808f012e029c2a584d10c060b0c2ca83fb04fe0f142cb82710bee0b142d18365082a105c1e9835f051e0a4429f855904620b9c1d9835705de088c0ba834902fa08540c3820d032208140cd81fd034a07d40d781eb037207840eb81cd038a06f40d985fd0bf60e3c12b859d079a0f2c2a045fb8002002c00a800f00260044207836b0a1e14442858017003a00d412982590be6048c092838308b2150c13b83cf0bfe0a7423184610b7a038c07680e90206036c07f85d90bc212dc15c82a506720c3c0fd81cb03e607540f481de8bfb0004005840d081e0c0418181b1033a06ec0c9831103120a940bf847305f20a522fbc0010016002400a80070026103c1c684c50a6e00a401f82810be6048c1c183f70b4e16742c983c10736099c2b246038002002c004801500060014204840b06d617cc0918383070a0dd427e83e50c0615642a2860106de0f2c2ff45f98002002400a800506d60e0400d8027007e0a0413285f302460e0c1c283750bf20e3c12b85f7080613f41f2856100d6022404e8073011a028c0288079012e15642cf83b90c0117de000800b00120054001800f000e004c002840908160da41b58381095a12bc2878537004600fc14085f3024604941c1838506ea17dc0358089013a01cc04680a30092012c027805300be018403a807700fa01fc04b85fd0a9610d421d844107a2168c1fb84070b4e167c1ca8457078e15142a3858507e61504130855c8bfb00240018007002600140088381095a12bc01f82810be6048c1c184d1085616541fd83c5076e16741fb83bb0b460f5c2a645f78012000c0038013000a00441c084ad095e009c13285f302460e0c1c285610abe101c1fd83d70b4617dc02f84d100e601bc2ca45f98012000c0078007002600140088381095a12bc01382650be6048c1c183850bf210542fe84d10c0617ec2b0840707f6168c2ca805f00e601ba2fdc00106d6007412c85f302460e0c04e85fb01460f0c04785428c070004004800506d20dac1c0802704ca17cc0918383070a100c1f385610a8e022404680748bfb0004002836906d60e04011802704ca17cc0918383070a0dd42fe840307ca1584035808900e60234028805300ee01e42a58559086a10ec30083cb04c2156a2fec00106d6007412c85f302460e0c2fb809d0bf6028c1e1808f0a8517de0008009000e004c0028369070212b4257802704ca17cc0918383070a0dd42b0855f080e10ec2d1854b00be01cc03345fb80020054007800506d20dac287801d04b217cc0918383070a022404e808d014601d403e808f0a8e150c1df85848bf300040058009002a000c007800700260014207836906d60e341c084ad095e131424d850f003a009c014825904ca17cc0918383070a0dd42fc8417070e157c0358089013a02a4039808d014602ac026804f00a2014c02a805b00ba017c03b807900fa01fc041808f012e029405385490a860f0c1e083bf0b0217ec2fb854b086a17f42d183f707d617fc30085590792164c13385648c03000400580070026102c20684af0be6048c092845b0aad17fe01185f302460e0c130855a8bfb002400a80050a5617cc091838508060f942d245f7800a00441c084d1085617dc2a645fb802a003c28883f5075e162a2fbc007002612b401f82810be6048c1c1843f07560eec2fb859508060f942d045f78012001c009800506da0e341c084ad095e00bc01e83fb04fe0f8c2cb85a304e20fac2b945f98002002c00480150006003c0038013000a0044204840b081e0da41b5836d071a0e0425685110a160074013802d005e00f412c82650be6048c1c1838506ea17e42fb8439087e0eac1d4855f00d6022404e80a900e6023405180ab0096015c02c805b00ee01e403f808f014a029c2a285670a96150c27e850107a613441e183c10ab216542c483fd04fe165c138857304de15ba2fcc0010016002400180050812102c1c0802704ca17cc0918383070a10ec1e8855f0a8a01ac039804a8bef00040048007002600140088369070212b401382650be6048c1c1838506ea17dc039806700d601bc2a5856109a210141fd85948bef00040058009002a000c0038013000a0044204840b06d20e04256802704ca17cc0918383070a0dd4025804f0a8a0f5c27e854d0abe0edc044808d00ee01fc2a584d10b2917d6000800506d60e0400e802704b209942f9812307060e141ba806300d201ac2a1855907fa15822f9c121023d) (ReplayFast.packedGroup 5 0x1c0098005002210341b4838b070212b428a8293057a17cc0918125070a0dd422c82970bf209b409384eb09a6135426b84db09b20afc144829b05460aec153835102560b4c1a4812d0272085409782d1068204c41678203026604dc0fd82c7059a07cc164813503d20b2c0ef829903aa12c40e5829503860bdc0dd817d060e061c0d2819b032117de000800b00120054001800f000e004c008840b06da12b424c8515002e0a3415e8253053a0bfc1818307033a06ec0c981c30312072c0bf81d502ee077c17881e902d207cc0b181fb05ca080c2fb828b0906114c30285b10bf613ac26d82bf05760d441a08349042918161c6848909160aa415683190642075a2fdc0010016002400a800700260044207838d098a148428a801704a617cc091812508b217e412f80cd01be03d406b80e9020602fc06480d901da171423685bd0b8212c42dd846f054a17a418884c706360aa22fbc0010016000c00784090816103424c8287051a055416e82df05c60b6c0b0815302ce0a14177842705f20a52301c0010016002400a8003000e004c002840908160da41b5836d070212b425784c50a6e006400d801d0046009c01f8259050209942f98123024a0e0c1c283750bf2097c2af806b011202740548073011a028c05580470092012c027805100a6015c02c805b00ba017c030807500ee01e403d807d011e025c05280a70b460fdc20383f50b4e180c2a585f70aa209541c9853f07de0e642c985fb0a86167c12b854108ae09842ae45fb800200141b585f302460e0c1c28375071e0f242ff86010ab117de00080150006003c003800506d20dac288802d007e0a042f9812307060e142fc826d024e0dcc1d583a90b4216741e383c3078217dc2fd84130a8e161c23c847b04de15b22fdc00100160054001800f000e004c204840b081e0da41c5836d071a12b4287850b005e17cc2fc826d024e15142c183eb0ad215ac13885748bef00141c0803d04fe1662301c0010016000c00280110812102c1b4836b070217cc09183850bf209b412f8127085612042a98547072615122fec0010016002400a8003001e001c009800500221024205840d06d20dac1b68381095a12bc24d84990a6e148428a80170032006c00e8021004e00b40198287051a0af4160815502ae0b840af825304b209942f98123024a0e0c1c2837508b217e4136825f024e0f5c2808415082e0f442af82c5051e0a440358089013a091c1b282e700e60234051835f05de011c024804f00b2016c03b808f046205d42a5835702fa11f423f8223030e0d240c882150336083410281fd03ea07ac0f081d7039a07140de81b30352)) (q (ReplayFast.packedGroup 4 0x57c0b2804504ca05440a7814d029605240a38145028617cc091812507060e141ba85f904da049c16185fd0542180c1f4826307120e1c16285a305220d9c02f8081014202cc176836100e6023405180b502e608cc032806700d201ac042808b01220254056817b06b215843008545030a08941fd85590bea151c0c7834b078e10041ff82570a82120423c8199042e15dc13a854b0556083c157842f075a0dec103859303fe0e741d381f7056e07b416c81e30282076409f81cf05ae071c09e81bf05aa0c2c09d81a9033e06540c581810bee118c14f85fb0c12114c26e828b057e0b741a882e30692058410a8167041a0bbc102817503fa05f40fa818703d606440f0819b03ae06940e68307038a06ec0de831106120a940d38473033a0a540c982f9031205fa304c0010016000c00780130812102c206836d09320a1c14686090962117c14a828505ee0bec0a9817d05e20b6c0c381690322058c0cd82e5034a181c16f8307051606ec30281c28c13002400a80070026004426285370a42005c01f8253050217cc09284590b7a034406b80c3019617c42e446078002002c00a8003001e004c008840906da1264287850b002e00341438253050a054c16d82df0516120c2d880cd01be035c07480b701b616a425b85da8bf700040058009002a) (q (ReplayFast.packedGroup 2 0x1584035808900e60234025805100a601e404185590b4a18041ef838907960e942ff83770a8917f6000800b00120054001800f000e004c00280110812102c206840f06d20dac1b68381095a12bc262849b09321274288850d0a1614ac29b85210a2a006c012802700660a1c14682bd0582010c0aa815705c2) (ReplayFast.packedGroup 1 0x10016002400a8003000a1024205836b070214ac01382650be6048c1c1838506ea17e413681270bfa100c27e83e507c2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x8002000000002011000040002000090040000020000810102000260 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8002000000002011000040002000090040000020000810102000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (ReplayFast.packedGroup 4 0x17e4141840708060fec16285f705860d9c1e983d106be0d841b282330482090c1ac854b0ab208941a884d109ea0d2c15f821709ba083c10381ff03ee07b40f181d90986130427482a5052a0be40bf8189032606740d381b103760c4418d82a909c212f42f685eb01ce03a406e45f9801200540018007002600141bc8381095a12bc29585370a42145401382bd058209942f98123070a17ec10a834904460d5c11885f907ae13f4280856305860b14123836506bd17ee000800b0006003c00380130812102c206840f06fe0df424d8499050e0a34147829102aa055c170815f05ce0bbc2fa81cb03aa077c0f481f303f6080c1068341040a0aec0fe84c3098207d4152829503d60be40f0817f03ae06240e68193062206740dd81b1034d17e6000800b0006001c00980050812102c206836b06f20dfc1be8381095e009c13285f3024604941c283750a8a012c04c8073014601a403580910ac60fa41c485f707ca156422d85568bef000400580090006001c009840908160dfc1be84ad095e15142d180ad016a02ca2fac0010016000c007840908161034207837f06fa126c24c8287051a0a3c148815502ae0b840af82e705de05d40be81870322066c0d281af0372070c18781bb054a06c423981a7052a067417c8193031205fa2f9c121023d) (q (ReplayFast.packedGroup 3 0x12bc28785110a5614dc290851500820af416080450be6048c1c283750bea072c0ea81df03d207cc0fd85fb042a0d241118357046217e4141840708060fec16285f705860d9c1e8835f06c20d94119824106b2152c112835109a20d2c15f821709ba17f415d8343040a0ce40fe82b903ea13942f281eb0216078408681d7020e0c642f684e7055117f6000800b00120054001800f000e004c00280110812102c206840f06d20dac1c6837906fe0df41c084ad095e126c24c852b0a6e148428a8041050e0a341478291057a0b040aa815705c2057c17382ef008a17cc0918125070a0dd422c85fb042a0d2411183570462) (ReplayFast.packedGroup 0 0x100120054001800f000e004c002801106d20e341cf8381095a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x8002000000002011000040002000090040000020000800202000220 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8002000000002011000040002000090040000020000800202000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x11642fc826d04be049c1eb8501082a105c1e8855f058a0a3c148806b01120274123836505ce01cc04680a306be0bbc0238049009e016402d8077011e08c40ba854b06ae05f423e847f0446061c1a48191042a066c106820503fa07d40f581e103ae07340e281bd036617f430183a507620eec1d4825d053a154c23182550a7e09bc2b885f70a86095c2a082750bf6035c06780d10b6e114c2de45fb80120054001800f000e004c262849b093a14dc2908027007e0a0413285f904be030c06280cb0b9617c42e445f7802a003c28883c307821622301c00100160014204836d070200642fc825f0aaa153c1d782550a7d17e6000800b00120054001800f000e004c00280110812102c1b48381095a12bc24d84990a5614dc2908515004e00bc01e8287051a0af4160815502ae0b840af82650be6048c1c1838506ea0474094845504d617e42198431086e10f42af806b01120274054824700e6023405180ab00960144029805500ba017c030807700f201fc04b80a70a96134430182c30b2a0fec13f83c50b2e09c42fb82c50b460d9420a841707a60d7c147829104620b9c1ab82ef044605d41a4817d042a061c1068191040a066c0fe81f503d607840eb81cd038a06f40d985fd0bf6181414e83cb0ab91816008801704a617cc092845908c611842de45fb802a000c00780110936143c285801d004e096413280e301da03a408180db01f2175c24185b68bfb0004005840d081e0c0418181b1033a06ec0c9831103120a940bf847305f20a522fbc0010016002400a80070026103c1c684c50a6e00a401f82810be6048c1c183f70b4e16742c983c10736099c2b246038002002c004801500060014204840b06d617cc0918383070a0dd427e83e50c0615642a2860106de0f2c2ff45f98002002400a800506d60e0400d8027007e0a0413285f302460e0c1c283750bf20e3c12b85f7080613f41f2856100d6022404e8073011a028c0288079012e15642cf83b90c0117de000800b00120054001800f000e004c002840908160da41b58381095a12bc2878537004600fc14085f3024604941c1838506ea17dc0358089013a01cc04680a30092012c027805300be018403a807700fa01fc04b85fd0a9610d421d844107a2168c1fb84070b4e167c1ca8457078e15142a3858507e61504130855c8bfb00240018007002600140088381095a12bc01f82810be6048c1c184d1085616541fd83c5076e16741fb83bb0b460f5c2a645f78012000c0038013000a00441c084ad095e009c13285f302460e0c1c285610abe101c1fd83d70b4617dc02f84d100e601bc2ca45f98012000c0078007002600140088381095a12bc01382650be6048c1c183850bf210542fe84d10c0617ec2b0840707f6168c2ca805f00e601ba2fdc00106d6007412c85f302460e0c04e85fb01460f0c04785428c070004004800506d20dac1c0802704ca17cc0918383070a100c1f385610a8e022404680748bfb0004002836906d60e04011802704ca17cc0918383070a0dd42fe840307ca1584035808900e60234028805300ee01e42a58559086a10ec30083cb04c2156a2fec00106d6007412c85f302460e0c2fb809d0bf6028c1e1808f0a8517de0008009000e004c0028369070212b4257802704ca17cc0918383070a0dd42b0855f080e10ec2d1854b00be01cc03345fb80020054007800506d20dac287801d04b217cc0918383070a022404e808d014601d403e808f0a8e150c1df85848bf300040058009002a000c007800700260014207836906d60e341c084ad095e131424d850f003a009c014825904ca17cc0918383070a0dd42fc8417070e157c0358089013a02a4039808d014602ac026804f00a2014c02a805b00ba017c03b807900fa01fc041808f012e029405385490a860f0c1e083bf0b0217ec2fb854b086a17f42d183f707d617fc30085590792164c13385648c03000400580070026102c20684af0be6048c092845b0aad17fe01185f302460e0c130855a8bfb002400a80050a5617cc091838508060f942d245f7800a00441c084d1085617dc2a645fb802a003c28883f5075e162a2fbc007002612b401f82810be6048c1c1843f07560eec2fb859508060f942d045f78012001c009800506da0e341c084ad095e00bc01e83fb04fe0f8c2cb85a304e20fac2b945f98002002c00480150006003c0038013000a0044204840b081e0da41b5836d071a0e0425685110a160074013802d005e00f412c82650be6048c1c1838506ea17e42fb8439087e0eac1d4855f00d6022404e80a900e6023405180ab0096015c02c805b00ee01e403f808f014a029c2a285670a96150c27e850107a613441e183c10ab216542c483fd04fe165c138857304de15ba2fcc0010016002400180050812102c1c0802704ca17cc0918383070a10ec1e8855f0a8a01ac039804a8bef00040048007002600140088369070212b401382650be6048c1c1838506ea17dc039806700d601bc2a5856109a210141fd85948bef00040058009002a000c0038013000a0044204840b06d20e04256802704ca17cc0918383070a0dd4025804f0a8a0f5c27e854d0abe0edc044808d00ee01fc2a584d10b2917d6000800506d60e0400e802704b209942f9812307060e141ba806300d201ac2a1855907fa15822f9c121023d) (q (ReplayFast.packedGroup 5 0x48c1c1838506ea17f420184fd07ca15840358089013a01cc04680a300a2014c03c80970ab218041c483cb074a17fc1c7859e8bfb00040058009002a000c007800700260014204840b081a103c1b58381095a12bc24d8499093a14ac29b85210a2a006c012802700660a1c14682bd058205540ab82e102be059402282650be6048c0928383070a0dd416185fd054217e41f4826307120e1c16285a305220d9c02f808101420bb41b08073011a028c0b9823300d201ac042809102f60d642b08601030a08942ac85f5031e0d2c20082570a82066410b8275041e081c0ff81f703da078c0ec81cf038e06fc1858603053a118c2fb84b108be0a54142815305b60564171816102ce0bbc17c817f0312064c0ce81a7061206f40e28313039a0a940eb84c303c20aec0f5834303ea08140fe45f78006003c008849b002e0074013825304b209942f9812508b217dc06b80cf01a216dc22985bc8bef002400a80070026131429b8521007e0a0406180cb0be21722301c0010016001c009840d081e0bfc1818307033a06ec0c9818902fe180c14a84c108e60aec1528343062208140e681fd03ae07d40f581e08c0700040058003001e1024205840f09320a1c14682f705f205f4177818702ce06440b0819b05c60c040ac830905b606f40a98313050a11bc15245f98002002c00480150006003c0038013000a1024205836906d60db41c084ad095e131429b8019003600740118027007e096414082650be6048c0928383070a0dd42fc826d024e157c0358089013a02a4039808d014602ac02380490096013c028805300ae016402d805d00be018403a807700f201ec03e808f012e029405385a307ee101c1fa85a70c06152c2fb84130a8e11e423d83a10bf609541b9853f07de0e642c986050a86167c12b854108ae09842ae4605800200141b585f302460e0c1c28375071e0f242ff86010ab117ee00a800f000e00141c08511005a00fc14085f302460e0c2fc825f0aa20eac1d4859d0782161c137856c8bef000400580150006003c0038013000a1024205840f06d20dac1c5836d071a0e04256850f0a160074017803d04b217cc09183830bf209b412f81270a8a0e4c1f583f1072a15442b4854307560efc2c1856b04e215d413f85988c0700040058003000a0044204840b06d20dac1c085f302460e142fc826d04be049c21584810aa6151c1c985448bfb00040058009002a000c007800700260014008840908160da41b5836d070212b4257849b093214dc2908515002e006400d801d0042009c0168033050e0a3415e82c102aa055c170815f04a6096413285f3024604941c1838506ea) (ReplayFast.packedGroup 0 0x8009002a00141b58381004e00fc14082650be6)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x8002000000002021000040002000090040000020000810102000260 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8002000000002021000040002000090040000020000810102000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1f04b5)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x20000000000000000000000000000000200000000 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000000000000000000000000000200000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x18497001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x8000000000000000000000000000000080000000000000000000000 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have b12 : plus l z d 12 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j3.mpr trivial)
  have b2 : plus l z d 2 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j4.mpr trivial)
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b69 : plus l z d 69 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j7.mp) (eq.mp a))
  have b50 : plus l z d 50 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 49 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j8.mp) (eq.mp a))
  have b60 : plus l z d 60 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
  have b102 : plus l z d 102 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
  by_cases h_109 : (∃ i,(z i).2.val=44 ∧ (z i).1≠(z 0).1)
  ·
    have b109 : plus l z d 109 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 109 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 44 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_109)
    by_cases h_45 : (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1)
    ·
      have b45 : plus l z d 45 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 44 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_45)
      exact peel_all [91,219] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b45,b109]) rfl
    ·
      have b45 : plus l z d 45 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 44 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_45) (eq.mp a))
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
          exact peel_all [33,161] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b16,b80]) rfl
        ·
          have b16 : plus l z d 16 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 15 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_16) (eq.mp a))
          exact peel_all [5,6,9,25,32,40,47,65,90,100,103,121,138,156,161,169,205,219] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b16,b20,b23,b32,b45,b50,b51,b60,b69,b78,b80,b84,b102,b109]) rfl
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
          exact peel_all [5,9,25,33,47,65,90,100,103,121,138,156,160,169,205,219] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b16,b23,b32,b45,b50,b51,b60,b69,b78,b80,b84,b102,b109]) rfl
        ·
          have b16 : plus l z d 16 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 15 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_16) (eq.mp a))
          exact peel_all [5,6,9,25,32,40,47,65,90,100,103,121,138,156,160,169,205,219] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b16,b20,b23,b32,b45,b50,b51,b60,b69,b78,b80,b84,b102,b109]) rfl
  ·
    have b109 : plus l z d 109 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 109 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 44 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_109) (eq.mp a))
    by_cases h_45 : (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1)
    ·
      have b45 : plus l z d 45 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 44 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_45)
      by_cases h_70 : (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1)
      ·
        have b70 : plus l z d 70 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 5 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_70)
        by_cases h_6 : (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1)
        ·
          have b6 : plus l z d 6 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_6)
          exact peel_all [5,9,13] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
        ·
          have b6 : plus l z d 6 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
          exact peel_all [5,6,9,12,25,40,47,65,91,100,103,121,138,141,156,169,205] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b12,b20,b23,b32,b45,b50,b51,b60,b69,b70,b78,b84,b102]) rfl
      ·
        have b70 : plus l z d 70 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 5 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_70) (eq.mp a))
        by_cases h_6 : (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1)
        ·
          have b6 : plus l z d 6 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_6)
          exact peel_all [5,9,13] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl <;> simp [b2,b4,b6]) rfl
        ·
          have b6 : plus l z d 6 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 5 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
          exact peel_all [5,6,9,25,40,47,65,91,100,103,121,138,140,156,169,205,218] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b23,b32,b45,b50,b51,b60,b69,b70,b78,b84,b102,b109]) rfl
    ·
      have b45 : plus l z d 45 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 44 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_45) (eq.mp a))
      by_cases h_93 : (∃ i,(z i).2.val=28 ∧ (z i).1≠(z 0).1)
      ·
        have b93 : plus l z d 93 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 93 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 28 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_93)
        by_cases h_29 : (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1)
        ·
          have b29 : plus l z d 29 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 28 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_29)
          exact peel_all [59,187] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b29,b93]) rfl
        ·
          have b29 : plus l z d 29 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 28 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_29) (eq.mp a))
          exact peel_all [5,6,9,25,47,58,65,90,100,103,121,138,156,169,187,205,218] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b23,b29,b32,b45,b50,b51,b60,b69,b78,b84,b93,b102,b109]) rfl
      ·
        have b93 : plus l z d 93 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 93 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 28 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_93) (eq.mp a))
        by_cases h_29 : (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1)
        ·
          have b29 : plus l z d 29 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 28 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_29)
          exact peel_all [5,6,9,25,40,47,59,65,90,100,103,121,138,156,169,186,205,218] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b23,b29,b32,b45,b50,b51,b60,b69,b78,b84,b93,b102,b109]) rfl
        ·
          have b29 : plus l z d 29 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 28 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_29) (eq.mp a))
          exact peel_all [5,6,9,25,40,47,58,65,90,100,103,121,138,156,169,186,205,218] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b23,b29,b32,b45,b50,b51,b60,b69,b78,b84,b93,b102,b109]) rfl
