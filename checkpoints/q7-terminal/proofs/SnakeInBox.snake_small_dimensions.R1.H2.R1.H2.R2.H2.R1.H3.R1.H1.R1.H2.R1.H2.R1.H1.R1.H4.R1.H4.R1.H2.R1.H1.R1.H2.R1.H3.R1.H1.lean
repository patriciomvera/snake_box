import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
namespace Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 39729766433) (leaf 466329117457))) (.fork (leaf 37934023614467) (.fork (leaf 4407807) (leaf 70926889590849)))) (.fork (.fork (leaf 85214231748627) (.fork (leaf 16084282273381965851) (leaf 128108474212521))) (.fork (leaf 56007327) (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 18 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (leaf 57842559) (.fork (leaf 72022508068867) (leaf 141304224768221)))) (.fork (.fork (leaf 52615184480) (.fork (leaf 55597677) (leaf 42548682827))) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 97318524526761) (leaf 16404059292234702979))))) :=
  ⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩⟩,⟨(monoC true 28 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 462973264647) (leaf 792339658304644127970357018656))) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 54516201) (leaf 132505178595529)))) (.fork (.fork (leaf 931005867666333557036501762136) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (leaf 125908377247941) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 112706183602189))) (.fork (leaf 66526963769369) (.fork (leaf 4522455) (leaf 56318661)))) (.fork (.fork (leaf 689) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (leaf 4588029) (.fork (leaf 54225993848) (leaf 135804115935383))))) :=
  ⟨⟨⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),⟨(incC true 2 4 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55794309) (.fork (leaf 4407735) (leaf 53332555800657))) (.fork (leaf 43219853397) (.fork (leaf 4489677) (leaf 66528440279127)))) (.fork (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 38118957065) (leaf 99509627953189))) (.fork (leaf 34636831121435) (.fork (leaf 4538825) (leaf 120409073868827))))) :=
  ⟨⟨⟨(monoC true 17 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56728311) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (leaf 95119231787051) (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 124807926014083) (leaf 57731273482311))) (.fork (leaf 452503003883) (.fork (leaf 52828443) (leaf 53328528793625))))) :=
  ⟨⟨⟨(monoC true 22 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 14 28 5 (by decide +kernel)),⟨(monoC true 1 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 53332287332377))) (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 70926621089857) (leaf 85218258280467)))) (.fork (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 54139323))) (.fork (leaf 140204444672183) (.fork (leaf 4506029) (leaf 4538837))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69827243663423) (.fork (leaf 455724622579) (leaf 42817151055))) (.fork (leaf 53598585) (.fork (leaf 4506097) (leaf 470893077275)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 132503030833321) (leaf 67626072629275))) (.fork (leaf 107213323526147) (.fork (leaf 4563499) (leaf 54696447))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)) (by decide +kernel)),⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 5 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132505178579145) (.fork (leaf 72020360486915) (leaf 97318390046765))) (.fork (leaf 4489723) (.fork (leaf 51809779796) (leaf 4588005)))) (.fork (.fork (leaf 55450203) (.fork (leaf 42145980485) (leaf 435992208065))) (.fork (leaf 53330676293657) (.fork (leaf 114912723574861) (leaf 57285435))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 7 (by decide)),⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 56367819) (leaf 124801751244899))) (.fork (leaf 54352341) (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333)))) (.fork (.fork (leaf 96214717030447) (.fork (leaf 70927023808577) (leaf 15976165094388424707))) (.fork (leaf 70925010280529) (.fork (leaf 43756789853) (leaf 139104664330421))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 9 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571523) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (leaf 137996964618299) (.fork (leaf 4424185) (leaf 1049843277505555235159850156072)))) (.fork (.fork (leaf 58384741) (.fork (leaf 4571561) (leaf 841863304062557166928214507540))) (.fork (leaf 139105067229307) (.fork (leaf 49796268086) (leaf 55220799))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 49 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702591025205) (.fork (leaf 138003407790235) (leaf 112706183635021))) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 70926889525313) (leaf 85216110829595)))) (.fork (.fork (leaf 15940131898786537499) (.fork (leaf 136905372803241) (leaf 136901614280873))) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 44964896879) (leaf 35738356211743))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 4424109) (leaf 4440533))) (.fork (leaf 69827243728991) (.fork (leaf 4587973) (leaf 55614063)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 53565813) (leaf 4424177))) (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 26 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709622493337) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (leaf 130307497500845) (.fork (leaf 120407060602907) (leaf 56548065)))) (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 4538767) (leaf 54663675))) (.fork (leaf 58384665) (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 4 (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩,⟨(endC h 11 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473317) (.fork (leaf 4571573) (leaf 623))) (.fork (leaf 53205321) (.fork (leaf 1064685864255900868649226977326) (leaf 141304224751841)))) (.fork (.fork (leaf 461496689413) (.fork (leaf 42686259806) (leaf 70927023349823))) (.fork (leaf 444985893593) (.fork (leaf 100617059377319) (leaf 58203051))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 3 2 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 9 19 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358985951) (.fork (leaf 457201197817) (leaf 4522423))) (.fork (leaf 647) (.fork (leaf 55528894341157) (leaf 4587981)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 575))) (.fork (leaf 4530727) (.fork (leaf 140203907735727) (leaf 464852542219))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),⟨(monoC true 27 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99515801968661) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 58384725) (leaf 140204578660475)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100))) (.fork (leaf 53332689936415) (.fork (leaf 139103322218653) (leaf 53008689))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 4571549) (leaf 57105189))) (.fork (leaf 66526426865689) (.fork (leaf 141304358969569) (leaf 35737416622125)))) (.fork (.fork (leaf 4407767) (.fork (leaf 85218258542619) (leaf 68727060930605))) (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 45636067449))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 443643552467) (.fork (leaf 1143928535577249675705230868558) (leaf 136905775308983))) (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 53332690018391)))) (.fork (.fork (leaf 4489725) (.fork (leaf 96214716899371) (leaf 693292364427837485998026178580))) (.fork (leaf 53823291506) (.fork (leaf 1005271995260933923337441165334) (leaf 641))))) :=
  ⟨⟨⟨(incC true 8 16 5 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),⟨(monoC true 29 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 128106594902153) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (leaf 57613155) (.fork (leaf 136904298930329) (leaf 4456905)))) (.fork (.fork (leaf 16228415060087103611) (.fork (leaf 464449839883) (leaf 129207986053219))) (.fork (leaf 137997098901619) (.fork (leaf 130303739076653) (leaf 4588027))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 27 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52212482138) (.fork (leaf 631) (leaf 437334549187))) (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4506031)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533))))) :=
  ⟨⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58399683) (.fork (leaf 70927023611969) (leaf 132506789388457))) (.fork (leaf 136901614297269) (.fork (leaf 655) (leaf 67623924883483)))) (.fork (.fork (leaf 53959077) (.fork (leaf 473577759523) (leaf 583))) (.fork (leaf 4538827) (.fork (leaf 88521223397517) (leaf 56908557))))) :=
  ⟨⟨⟨(monoC true 31 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 4 (by decide)),⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48856629288) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 4424105)))) (.fork (.fork (leaf 58384761) (.fork (leaf 140204713140347) (leaf 101716973494325))) (.fork (leaf 593) (.fork (leaf 121506572230797) (leaf 48934106505241))))) :=
  ⟨⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 59 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 70926889525345) (leaf 85214231748619))) (.fork (leaf 16079778123998781467) (.fork (leaf 136905372803273) (leaf 458812007165)))) (.fork (.fork (leaf 101716973658265) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (leaf 35738356211759) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(incC true 18 37 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424149) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (leaf 635) (.fork (leaf 35737953558581) (leaf 437603017411)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (leaf 123709622493385) (.fork (leaf 132507057627309) (leaf 56531679))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 54532587) (leaf 72019286728707))) (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 4424165)))) (.fork (.fork (leaf 55401045) (.fork (leaf 4522421) (leaf 615))) (.fork (leaf 139103053652125) (.fork (leaf 114912724033613) (leaf 1064700371365736244199323451438))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 4 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66526426767385) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (leaf 124801482793059) (.fork (leaf 5014110) (leaf 54303183)))) (.fork (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 99517413531813))) (.fork (leaf 58186665) (.fork (leaf 141304358985975) (leaf 54494462076))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 30 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407703) (.fork (leaf 645) (leaf 53778831))) (.fork (leaf 4506061) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)))) (.fork (.fork (leaf 57645927) (.fork (leaf 4407731) (leaf 68725718556749))) (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 4587977))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 464718308107) (.fork (leaf 129208120270947) (leaf 54876693))) (.fork (leaf 137997233119347) (.fork (leaf 140204578857083) (leaf 124808194449539)))) (.fork (.fork (leaf 55253571) (.fork (leaf 139103322218701) (leaf 4522397))) (.fork (leaf 57088803) (.fork (leaf 70926620958785) (leaf 16408510665058967587))))) :=
  ⟨⟨⟨(incC true 22 44 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 14 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56171187) (.fork (leaf 45501833335) (leaf 69823350956063))) (.fork (leaf 443509318355) (.fork (leaf 58006419) (leaf 107211175518211)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4440573) (leaf 4587989))) (.fork (leaf 69827243532351) (.fork (leaf 1084509830362490931464203714614) (leaf 639))))) :=
  ⟨⟨⟨(monoC true 19 7 (by decide)),⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 8 16 4 (by decide +kernel)),⟨(monoC true 29 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35737953542169) (.fork (leaf 4530727) (leaf 53332555767885))) (.fork (leaf 136904298930377) (.fork (leaf 955748349207967563039883952259) (leaf 16480616639220310139)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 4588001) (leaf 58384685))) (.fork (leaf 72022507970563) (.fork (leaf 4522491) (leaf 51944013910))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 629) (.fork (leaf 110512261111943) (leaf 4456879))) (.fork (leaf 123709622509769) (.fork (leaf 16228362279233740827) (leaf 461765157637)))) (.fork (.fork (leaf 124802288115811) (.fork (leaf 1188499817268446144018875940960) (leaf 985462536780692576485103419406))) (.fork (leaf 445254361817) (.fork (leaf 931005867666333555936184696888) (leaf 58383297))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 9 19 6 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023743073) (.fork (leaf 15971660945005240323) (leaf 136905372803301))) (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 53942691) (leaf 134705544077493))) (.fork (leaf 4596271) (.fork (leaf 52231030431771) (leaf 56892171))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 18 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 139105067163771)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 4325755) (leaf 4596271))) (.fork (leaf 61029942616163) (.fork (leaf 452368769771) (leaf 123709890928845))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),⟨(incC true 14 28 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 112707257376845) (leaf 53332287332425))) (.fork (leaf 70926889394241) (.fork (leaf 85218258313243) (leaf 15935627749403353115)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 871577492225609516479488393296))) (.fork (leaf 671) (.fork (leaf 69823350956087) (leaf 54122937))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750412365) (.fork (leaf 4456865) (leaf 473980461859))) (.fork (leaf 74225826193411) (.fork (leaf 4440493) (leaf 4473301)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174))) (.fork (leaf 5218380) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 3, 65, 67] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel)),⟨(incC true 16 32 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 470758843163) (leaf 67626341195803))) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 16476099295160590435) (leaf 139104127393965)))) (.fork (.fork (leaf 463241732871) (.fork (leaf 125909315919971) (leaf 46440415236))) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 21 42 8 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (missingC h 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72018749874179) (.fork (leaf 1119161876109595754168954421316) (leaf 56630151028807))) (.fork (leaf 55433817) (.fork (leaf 41877512257) (leaf 435857973953)))) (.fork (.fork (leaf 121510062301261) (.fork (leaf 57269049) (leaf 141304224751809))) (.fork (leaf 56351433) (.fork (leaf 54335955) (leaf 4506063))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 6 (by decide)),⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 20 7 (by decide)),⟨(monoC true 9 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62128917192781) (.fork (leaf 96218610196615) (leaf 476799378221))) (.fork (leaf 70927023808625) (.fork (leaf 55827081) (leaf 43488321625)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 472369652513) (leaf 132507191861423))) (.fork (leaf 48185458718) (.fork (leaf 127008828055651) (leaf 55024167))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4309291) (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408))) (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261)))) (.fork (.fork (leaf 452771472107) (.fork (leaf 69825498701855) (leaf 139103053717709))) (.fork (leaf 467805692693) (.fork (leaf 66526963769417) (leaf 62129722466349))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 14 28 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 24 49 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 460288582399) (leaf 681))) (.fork (leaf 124805778268291) (.fork (leaf 475322802985) (leaf 4522493)))) (.fork (.fork (leaf 55777923) (.fork (leaf 53746059) (leaf 4424141))) (.fork (leaf 68725987057741) (.fork (leaf 4440451) (leaf 4473289))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),⟨(incC true 19 38 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 5 (by decide)),⟨(monoC true 6 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 46732801155093))) (.fork (leaf 47245819920) (.fork (leaf 133606032564323) (leaf 137997098901611)))) (.fork (.fork (leaf 141304224768245) (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343))) (.fork (leaf 42414448713) (.fork (leaf 66528306044981) (leaf 16512158879041675419))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56498907) (.fork (leaf 140200551833775) (leaf 124802288148579))) (.fork (leaf 133) (.fork (leaf 54483429) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 4522487) (.fork (leaf 478410187567) (leaf 131403384971311))) (.fork (leaf 70926889590897) (.fork (leaf 136904835899593) (leaf 55990941))))) :=
  ⟨⟨⟨(monoC true 21 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel)),⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 44025258081) (leaf 35738221977645))) (.fork (leaf 112711552966797) (.fork (leaf 442032743119) (leaf 57826173)))) (.fork (.fork (leaf 39192829977) (.fork (leaf 134702322065461) (leaf 121506840682651))) (.fork (leaf 466194883345) (.fork (leaf 451160662759) (leaf 139105066262651))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel)),⟨(incC true 7 14 4 (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 11 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 23 47 8 (by decide +kernel)),⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765))) (.fork (leaf 70925010083873) (.fork (leaf 470624609051) (leaf 136904298930389)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 139104127590573) (leaf 102814874558491))) (.fork (leaf 463107498759) (.fork (leaf 792339658304644129070137147424) (leaf 4456929))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel)),⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 21 42 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004481400955) (.fork (leaf 51272843340) (leaf 4440549))) (.fork (leaf 55417431) (.fork (leaf 41743278143) (leaf 53188935)))) (.fork (.fork (leaf 4334095) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686))) (.fork (leaf 141304224751857) (.fork (leaf 16512123694669062235) (leaf 56335047))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 5 (by decide)),⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 125906229502117) (leaf 476665144109)))) (.fork (.fork (leaf 141304358985967) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (leaf 43354087511) (.fork (leaf 29140078338053) (leaf 4538829))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩,⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 123708011454621) (leaf 472235418401))) (.fork (leaf 38521659407) (.fork (leaf 99513654517813) (leaf 4505987)))) (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 140203907735759) (leaf 133606166782051))) (.fork (leaf 54893079) (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 12 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384719) (.fork (leaf 140204578791547) (leaf 124808731320451))) (.fork (leaf 65428391780451) (.fork (leaf 452637237995) (leaf 134702322327605)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 4972590) (leaf 123709890863261))) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 4538781) (leaf 467671458581))))) :=
  ⟨⟨⟨(endC h 38 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel)),⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48933972287513) (.fork (leaf 141304358969585) (leaf 136905775325399))) (.fork (leaf 70926084087873) (.fork (leaf 62129722662957) (leaf 16404006515675783203)))) (.fork (.fork (leaf 460154348287) (.fork (leaf 679) (leaf 54155709))) (.fork (leaf 4571553) (.fork (leaf 4571565) (leaf 4465183))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 19 38 7 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 945862961526514563876414799934) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 66524816023605)))) (.fork (.fork (leaf 1138976170883411369896697168012) (.fork (leaf 4407683) (leaf 16476112489837125755))) (.fork (leaf 56695539) (.fork (leaf 127008962797667) (leaf 54712833))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨(monoC true 22 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506252353741) (.fork (leaf 137997233135739) (leaf 1158785629216065251710269030484))) (.fork (leaf 42280214599) (.fork (leaf 53332555735117) (leaf 136904298930391)))) (.fork (.fork (leaf 16223858129850556443) (.fork (leaf 138004750229731) (leaf 124801482776643))) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 931005867666333557035696324664) (leaf 4456951))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 478275953455) (.fork (leaf 48934106603545) (leaf 140204578824415))) (.fork (leaf 70927023743041) (.fork (leaf 132506789388489) (leaf 55974555)))) (.fork (.fork (leaf 43891023967) (.fork (leaf 67623924949019) (leaf 441898509007))) (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 57809787) (leaf 39058595863))))) :=
  ⟨⟨⟨(incC true 31 62 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel)),⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140203773255855) (.fork (leaf 88521223397525) (leaf 466060649233))) (.fork (leaf 47830836387863) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451)))) (.fork (.fork (leaf 451026428647) (.fork (leaf 137996964552763) (leaf 1049828770395719859609753681960))) (.fork (leaf 58384753) (.fork (leaf 139105067032699) (leaf 124807791796355))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 13 26 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 55 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 65427989127267) (.fork (leaf 50064736314) (leaf 55237185))) (.fork (leaf 139103322218709) (.fork (leaf 52642485) (leaf 35736342749209)))) (.fork (.fork (leaf 4440477) (.fork (leaf 57072417) (leaf 131403384938543))) (.fork (leaf 66526963769429) (.fork (leaf 85216110796819) (leaf 56154801))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),⟨(incC true 0 1 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 45099130993) (.fork (leaf 35738356146207) (leaf 62127843434573))) (.fork (leaf 140204444672215) (.fork (leaf 57990033) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4522453) (.fork (leaf 66528037642341) (leaf 53286355050))) (.fork (leaf 118209782145159) (.fork (leaf 55630449) (leaf 5218508))))) :=
  ⟨⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel)),⟨(monoC true 29 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140202833862863) (.fork (leaf 4489713) (leaf 67626072694811))) (.fork (leaf 4538849) (.fork (leaf 123709085556937) (leaf 72019286745091)))) (.fork (.fork (leaf 4555237) (.fork (leaf 625) (leaf 141304224686305))) (.fork (leaf 62126769446957) (.fork (leaf 53332287299657) (leaf 461630923525))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 445120127705) (.fork (leaf 58219437) (leaf 140204578889967))) (.fork (leaf 70927023808609) (.fork (leaf 457335431929) (leaf 4571575)))) (.fork (.fork (leaf 649) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493))) (.fork (leaf 4571571) (.fork (leaf 4407755) (leaf 112706183602251))))) :=
  ⟨⟨⟨(incC true 9 19 5 (by decide +kernel)),⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel)),⟨(incC true 17 35 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 46734412161093) (leaf 133606435217507))) (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 58384737)))) (.fork (.fork (leaf 72018481422339) (.fork (leaf 138005018534011) (leaf 97318389293101))) (.fork (leaf 125908377215173) (.fork (leaf 117110136348821) (leaf 121510330736797))))) :=
  ⟨⟨⟨(monoC true 23 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 13 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112707257475149) (.fork (leaf 12644987756547) (leaf 53332287234073))) (.fork (leaf 141304358904033) (.fork (leaf 62125695688749) (leaf 86322064891931)))) (.fork (.fork (leaf 46173003905) (.fork (leaf 443777786579) (leaf 124806046703747))) (.fork (leaf 58039191) (.fork (leaf 66524279119897) (leaf 53762445))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 29 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 138005287166179) (leaf 123705863938201))) (.fork (leaf 57629541) (.fork (leaf 4506057) (leaf 464584073995)))) (.fork (.fork (leaf 47380054034) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 137997098901595) (leaf 58384705))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 27 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72020360585219) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991))) (.fork (leaf 633) (.fork (leaf 110512261243017) (leaf 437468783299)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))) (.fork (leaf 99517815234611) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917))) (.fork (leaf 56515293) (.fork (leaf 1105924) (leaf 54499815)))) (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 7129) (leaf 53332287348761))) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 70926889590881) (leaf 136904835899561))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 21 6 (by decide)),⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 657) (leaf 473711993635))) (.fork (leaf 585) (.fork (leaf 109410601984131) (leaf 112705378295877)))) (.fork (.fork (leaf 56924943) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852))) (.fork (leaf 4555257) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 23 9 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 39729766433) (leaf 466329117457))) (.fork (leaf 37934023614467) (.fork (leaf 4407807) (leaf 70926889590849)))) (.fork (.fork (leaf 85214231748627) (.fork (leaf 16084282273381965851) (leaf 128108474212521))) (.fork (leaf 56007327) (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712))))) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (leaf 57842559) (.fork (leaf 72022508068867) (leaf 141304224768221)))) (.fork (.fork (leaf 52615184480) (.fork (leaf 55597677) (leaf 42548682827))) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 97318524526761) (leaf 16404059292234702979)))))) (.fork (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 462973264647) (leaf 792339658304644127970357018656))) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 54516201) (leaf 132505178595529)))) (.fork (.fork (leaf 931005867666333557036501762136) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (leaf 125908377247941) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) (.fork (.fork (.fork (leaf 41206341687) (.fork (leaf 434381398715) (leaf 112706183602189))) (.fork (leaf 66526963769369) (.fork (leaf 4522455) (leaf 56318661)))) (.fork (.fork (leaf 689) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (leaf 4588029) (.fork (leaf 54225993848) (leaf 135804115935383))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55794309) (.fork (leaf 4407735) (leaf 53332555800657))) (.fork (leaf 43219853397) (.fork (leaf 4489677) (leaf 66528440279127)))) (.fork (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 38118957065) (leaf 99509627953189))) (.fork (leaf 34636831121435) (.fork (leaf 4538825) (leaf 120409073868827))))) (.fork (.fork (.fork (leaf 56728311) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (leaf 95119231787051) (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 139105066770555) (.fork (leaf 124807926014083) (leaf 57731273482311))) (.fork (leaf 452503003883) (.fork (leaf 52828443) (leaf 53328528793625)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 53332287332377))) (.fork (leaf 1163737994057491022557568614486) (.fork (leaf 70926621089857) (leaf 85218258280467)))) (.fork (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 54139323))) (.fork (leaf 140204444672183) (.fork (leaf 4506029) (leaf 4538837))))) (.fork (.fork (.fork (leaf 69827243663423) (.fork (leaf 455724622579) (leaf 42817151055))) (.fork (leaf 53598585) (.fork (leaf 4506097) (leaf 470893077275)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 132503030833321) (leaf 67626072629275))) (.fork (leaf 107213323526147) (.fork (leaf 4563499) (leaf 54696447)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132505178579145) (.fork (leaf 72020360486915) (leaf 97318390046765))) (.fork (leaf 4489723) (.fork (leaf 51809779796) (leaf 4588005)))) (.fork (.fork (leaf 55450203) (.fork (leaf 42145980485) (leaf 435992208065))) (.fork (leaf 53330676293657) (.fork (leaf 114912723574861) (leaf 57285435))))) (.fork (.fork (.fork (leaf 4407727) (.fork (leaf 56367819) (leaf 124801751244899))) (.fork (leaf 54352341) (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333)))) (.fork (.fork (leaf 96214717030447) (.fork (leaf 70927023808577) (leaf 15976165094388424707))) (.fork (leaf 70925010280529) (.fork (leaf 43756789853) (leaf 139104664330421)))))) (.fork (.fork (.fork (.fork (leaf 4571523) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (leaf 137996964618299) (.fork (leaf 4424185) (leaf 1049843277505555235159850156072)))) (.fork (.fork (leaf 58384741) (.fork (leaf 4571561) (leaf 841863304062557166928214507540))) (.fork (leaf 139105067229307) (.fork (leaf 49796268086) (leaf 55220799))))) (.fork (.fork (.fork (leaf 134702591025205) (.fork (leaf 138003407790235) (leaf 112706183635021))) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 70926889525313) (leaf 85216110829595)))) (.fork (.fork (leaf 15940131898786537499) (.fork (leaf 136905372803241) (leaf 136901614280873))) (.fork (leaf 871577491081897872010833952800) (.fork (leaf 44964896879) (leaf 35738356211743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523156041) (.fork (leaf 4424109) (leaf 4440533))) (.fork (leaf 69827243728991) (.fork (leaf 4587973) (leaf 55614063)))) (.fork (.fork (leaf 140202833862871) (.fork (leaf 53565813) (leaf 4424177))) (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 123709622493337) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (leaf 130307497500845) (.fork (leaf 120407060602907) (leaf 56548065)))) (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 4538767) (leaf 54663675))) (.fork (leaf 58384665) (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454)))))) (.fork (.fork (.fork (.fork (leaf 4473317) (.fork (leaf 4571573) (leaf 623))) (.fork (leaf 53205321) (.fork (leaf 1064685864255900868649226977326) (leaf 141304224751841)))) (.fork (.fork (leaf 461496689413) (.fork (leaf 42686259806) (leaf 70927023349823))) (.fork (leaf 444985893593) (.fork (leaf 100617059377319) (leaf 58203051))))) (.fork (.fork (.fork (leaf 141304358985951) (.fork (leaf 457201197817) (leaf 4522423))) (.fork (leaf 647) (.fork (leaf 55528894341157) (leaf 4587981)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 575))) (.fork (leaf 4530727) (.fork (leaf 140203907735727) (leaf 464852542219))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99515801968661) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 58384725) (leaf 140204578660475)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100))) (.fork (leaf 53332689936415) (.fork (leaf 139103322218653) (leaf 53008689))))) (.fork (.fork (.fork (leaf 53330676293663) (.fork (leaf 4571549) (leaf 57105189))) (.fork (leaf 66526426865689) (.fork (leaf 141304358969569) (leaf 35737416622125)))) (.fork (.fork (leaf 4407767) (.fork (leaf 85218258542619) (leaf 68727060930605))) (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 45636067449)))))) (.fork (.fork (.fork (.fork (leaf 443643552467) (.fork (leaf 1143928535577249675705230868558) (leaf 136905775308983))) (.fork (leaf 124805644050563) (.fork (leaf 58022805) (leaf 53332690018391)))) (.fork (.fork (leaf 4489725) (.fork (leaf 96214716899371) (leaf 693292364427837485998026178580))) (.fork (leaf 53823291506) (.fork (leaf 1005271995260933923337441165334) (leaf 641))))) (.fork (.fork (.fork (leaf 128106594902153) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (leaf 57613155) (.fork (leaf 136904298930329) (leaf 4456905)))) (.fork (.fork (leaf 16228415060087103611) (.fork (leaf 464449839883) (leaf 129207986053219))) (.fork (leaf 137997098901619) (.fork (leaf 130303739076653) (leaf 4588027))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52212482138) (.fork (leaf 631) (leaf 437334549187))) (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4506031)))) (.fork (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (leaf 124801482776611) (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533))))) (.fork (.fork (.fork (leaf 58399683) (.fork (leaf 70927023611969) (leaf 132506789388457))) (.fork (leaf 136901614297269) (.fork (leaf 655) (leaf 67623924883483)))) (.fork (.fork (leaf 53959077) (.fork (leaf 473577759523) (leaf 583))) (.fork (leaf 4538827) (.fork (leaf 88521223397517) (leaf 56908557)))))) (.fork (.fork (.fork (.fork (leaf 48856629288) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 4424105)))) (.fork (.fork (leaf 58384761) (.fork (leaf 140204713140347) (leaf 101716973494325))) (.fork (leaf 593) (.fork (leaf 121506572230797) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 4432411) (.fork (leaf 70926889525345) (leaf 85214231748619))) (.fork (leaf 16079778123998781467) (.fork (leaf 136905372803273) (leaf 458812007165)))) (.fork (.fork (leaf 101716973658265) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (leaf 35738356211759) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (leaf 635) (.fork (leaf 35737953558581) (leaf 437603017411)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (leaf 123709622493385) (.fork (leaf 132507057627309) (leaf 56531679))))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 54532587) (leaf 72019286728707))) (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 4424165)))) (.fork (.fork (leaf 55401045) (.fork (leaf 4522421) (leaf 615))) (.fork (leaf 139103053652125) (.fork (leaf 114912724033613) (leaf 1064700371365736244199323451438)))))) (.fork (.fork (.fork (.fork (leaf 66526426767385) (.fork (leaf 68726792233005) (leaf 16516627844052246619))) (.fork (leaf 124801482793059) (.fork (leaf 5014110) (leaf 54303183)))) (.fork (.fork (leaf 4407759) (.fork (leaf 53331750395977) (leaf 99517413531813))) (.fork (leaf 58186665) (.fork (leaf 141304358985975) (leaf 54494462076))))) (.fork (.fork (.fork (leaf 4407703) (.fork (leaf 645) (leaf 53778831))) (.fork (leaf 4506061) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)))) (.fork (.fork (leaf 57645927) (.fork (leaf 4407731) (leaf 68725718556749))) (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 4587977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 464718308107) (.fork (leaf 129208120270947) (leaf 54876693))) (.fork (leaf 137997233119347) (.fork (leaf 140204578857083) (leaf 124808194449539)))) (.fork (.fork (leaf 55253571) (.fork (leaf 139103322218701) (leaf 4522397))) (.fork (leaf 57088803) (.fork (leaf 70926620958785) (leaf 16408510665058967587))))) (.fork (.fork (.fork (leaf 56171187) (.fork (leaf 45501833335) (leaf 69823350956063))) (.fork (leaf 443509318355) (.fork (leaf 58006419) (leaf 107211175518211)))) (.fork (.fork (leaf 4555181) (.fork (leaf 4440573) (leaf 4587989))) (.fork (leaf 69827243532351) (.fork (leaf 1084509830362490931464203714614) (leaf 639)))))) (.fork (.fork (.fork (.fork (leaf 35737953542169) (.fork (leaf 4530727) (leaf 53332555767885))) (.fork (leaf 136904298930377) (.fork (leaf 955748349207967563039883952259) (leaf 16480616639220310139)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 4588001) (leaf 58384685))) (.fork (leaf 72022507970563) (.fork (leaf 4522491) (leaf 51944013910))))) (.fork (.fork (.fork (leaf 629) (.fork (leaf 110512261111943) (leaf 4456879))) (.fork (leaf 123709622509769) (.fork (leaf 16228362279233740827) (leaf 461765157637)))) (.fork (.fork (leaf 124802288115811) (.fork (leaf 1188499817268446144018875940960) (leaf 985462536780692576485103419406))) (.fork (leaf 445254361817) (.fork (leaf 931005867666333555936184696888) (leaf 58383297)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023743073) (.fork (leaf 15971660945005240323) (leaf 136905372803301))) (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 53942691) (leaf 134705544077493))) (.fork (leaf 4596271) (.fork (leaf 52231030431771) (leaf 56892171))))) (.fork (.fork (.fork (leaf 129207851311203) (.fork (leaf 55056939) (leaf 137996964552795))) (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 139105067163771)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 4325755) (leaf 4596271))) (.fork (leaf 61029942616163) (.fork (leaf 452368769771) (leaf 123709890928845)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 112707257376845) (leaf 53332287332425))) (.fork (leaf 70926889394241) (.fork (leaf 85218258313243) (leaf 15935627749403353115)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 871577492225609516479488393296))) (.fork (leaf 671) (.fork (leaf 69823350956087) (leaf 54122937))))) (.fork (.fork (.fork (leaf 53331750412365) (.fork (leaf 4456865) (leaf 473980461859))) (.fork (leaf 74225826193411) (.fork (leaf 4440493) (leaf 4473301)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174))) (.fork (leaf 5218380) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 470758843163) (leaf 67626341195803))) (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 16476099295160590435) (leaf 139104127393965)))) (.fork (.fork (leaf 463241732871) (.fork (leaf 125909315919971) (leaf 46440415236))) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061))))) (.fork (.fork (.fork (leaf 72018749874179) (.fork (leaf 1119161876109595754168954421316) (leaf 56630151028807))) (.fork (leaf 55433817) (.fork (leaf 41877512257) (leaf 435857973953)))) (.fork (.fork (leaf 121510062301261) (.fork (leaf 57269049) (leaf 141304224751809))) (.fork (leaf 56351433) (.fork (leaf 54335955) (leaf 4506063)))))) (.fork (.fork (.fork (.fork (leaf 62128917192781) (.fork (leaf 96218610196615) (leaf 476799378221))) (.fork (leaf 70927023808625) (.fork (leaf 55827081) (leaf 43488321625)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 472369652513) (leaf 132507191861423))) (.fork (leaf 48185458718) (.fork (leaf 127008828055651) (leaf 55024167))))) (.fork (.fork (.fork (leaf 4309291) (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408))) (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261)))) (.fork (.fork (leaf 452771472107) (.fork (leaf 69825498701855) (leaf 139103053717709))) (.fork (leaf 467805692693) (.fork (leaf 66526963769417) (leaf 62129722466349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 460288582399) (leaf 681))) (.fork (leaf 124805778268291) (.fork (leaf 475322802985) (leaf 4522493)))) (.fork (.fork (leaf 55777923) (.fork (leaf 53746059) (leaf 4424141))) (.fork (leaf 68725987057741) (.fork (leaf 4440451) (leaf 4473289))))) (.fork (.fork (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 46732801155093))) (.fork (leaf 47245819920) (.fork (leaf 133606032564323) (leaf 137997098901611)))) (.fork (.fork (leaf 141304224768245) (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343))) (.fork (leaf 42414448713) (.fork (leaf 66528306044981) (leaf 16512158879041675419)))))) (.fork (.fork (.fork (.fork (leaf 56498907) (.fork (leaf 140200551833775) (leaf 124802288148579))) (.fork (leaf 133) (.fork (leaf 54483429) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 4522487) (.fork (leaf 478410187567) (leaf 131403384971311))) (.fork (leaf 70926889590897) (.fork (leaf 136904835899593) (leaf 55990941))))) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 44025258081) (leaf 35738221977645))) (.fork (leaf 112711552966797) (.fork (leaf 442032743119) (leaf 57826173)))) (.fork (.fork (leaf 39192829977) (.fork (leaf 134702322065461) (leaf 121506840682651))) (.fork (leaf 466194883345) (.fork (leaf 451160662759) (leaf 139105066262651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765))) (.fork (leaf 70925010083873) (.fork (leaf 470624609051) (leaf 136904298930389)))) (.fork (.fork (leaf 62129856700463) (.fork (leaf 139104127590573) (leaf 102814874558491))) (.fork (leaf 463107498759) (.fork (leaf 792339658304644129070137147424) (leaf 4456929))))) (.fork (.fork (.fork (leaf 138004481400955) (.fork (leaf 51272843340) (leaf 4440549))) (.fork (leaf 55417431) (.fork (leaf 41743278143) (leaf 53188935)))) (.fork (.fork (leaf 4334095) (.fork (leaf 57252663) (leaf 1064700371882249584611865968686))) (.fork (leaf 141304224751857) (.fork (leaf 16512123694669062235) (leaf 56335047)))))) (.fork (.fork (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (leaf 1242968575345848894931856703606) (.fork (leaf 125906229502117) (leaf 476665144109)))) (.fork (.fork (leaf 141304358985967) (.fork (leaf 54628696190) (leaf 55810695))) (.fork (leaf 43354087511) (.fork (leaf 29140078338053) (leaf 4538829))))) (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 123708011454621) (leaf 472235418401))) (.fork (leaf 38521659407) (.fork (leaf 99513654517813) (leaf 4505987)))) (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 140203907735759) (leaf 133606166782051))) (.fork (leaf 54893079) (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58384719) (.fork (leaf 140204578791547) (leaf 124808731320451))) (.fork (leaf 65428391780451) (.fork (leaf 452637237995) (leaf 134702322327605)))) (.fork (.fork (leaf 69825498701903) (.fork (leaf 4972590) (leaf 123709890863261))) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 4538781) (leaf 467671458581))))) (.fork (.fork (.fork (leaf 48933972287513) (.fork (leaf 141304358969585) (leaf 136905775325399))) (.fork (leaf 70926084087873) (.fork (leaf 62129722662957) (leaf 16404006515675783203)))) (.fork (.fork (leaf 460154348287) (.fork (leaf 679) (leaf 54155709))) (.fork (leaf 4571553) (.fork (leaf 4571565) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 945862961526514563876414799934) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 66524816023605)))) (.fork (.fork (leaf 1138976170883411369896697168012) (.fork (leaf 4407683) (leaf 16476112489837125755))) (.fork (leaf 56695539) (.fork (leaf 127008962797667) (leaf 54712833))))) (.fork (.fork (.fork (leaf 132506252353741) (.fork (leaf 137997233135739) (leaf 1158785629216065251710269030484))) (.fork (leaf 42280214599) (.fork (leaf 53332555735117) (leaf 136904298930391)))) (.fork (.fork (leaf 16223858129850556443) (.fork (leaf 138004750229731) (leaf 124801482776643))) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 931005867666333557035696324664) (leaf 4456951))))))) (.fork (.fork (.fork (.fork (.fork (leaf 478275953455) (.fork (leaf 48934106603545) (leaf 140204578824415))) (.fork (leaf 70927023743041) (.fork (leaf 132506789388489) (leaf 55974555)))) (.fork (.fork (leaf 43891023967) (.fork (leaf 67623924949019) (leaf 441898509007))) (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 57809787) (leaf 39058595863))))) (.fork (.fork (.fork (leaf 140203773255855) (.fork (leaf 88521223397525) (leaf 466060649233))) (.fork (leaf 47830836387863) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451)))) (.fork (.fork (leaf 451026428647) (.fork (leaf 137996964552763) (leaf 1049828770395719859609753681960))) (.fork (leaf 58384753) (.fork (leaf 139105067032699) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (leaf 65427989127267) (.fork (leaf 50064736314) (leaf 55237185))) (.fork (leaf 139103322218709) (.fork (leaf 52642485) (leaf 35736342749209)))) (.fork (.fork (leaf 4440477) (.fork (leaf 57072417) (leaf 131403384938543))) (.fork (leaf 66526963769429) (.fork (leaf 85216110796819) (leaf 56154801))))) (.fork (.fork (.fork (leaf 45099130993) (.fork (leaf 35738356146207) (leaf 62127843434573))) (.fork (leaf 140204444672215) (.fork (leaf 57990033) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 4522453) (.fork (leaf 66528037642341) (leaf 53286355050))) (.fork (leaf 118209782145159) (.fork (leaf 55630449) (leaf 5218508)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202833862863) (.fork (leaf 4489713) (leaf 67626072694811))) (.fork (leaf 4538849) (.fork (leaf 123709085556937) (leaf 72019286745091)))) (.fork (.fork (leaf 4555237) (.fork (leaf 625) (leaf 141304224686305))) (.fork (leaf 62126769446957) (.fork (leaf 53332287299657) (leaf 461630923525))))) (.fork (.fork (.fork (leaf 445120127705) (.fork (leaf 58219437) (leaf 140204578889967))) (.fork (leaf 70927023808609) (.fork (leaf 457335431929) (leaf 4571575)))) (.fork (.fork (leaf 649) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493))) (.fork (leaf 4571571) (.fork (leaf 4407755) (leaf 112706183602251)))))) (.fork (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 46734412161093) (leaf 133606435217507))) (.fork (leaf 55040553) (.fork (leaf 137996964618331) (leaf 58384737)))) (.fork (.fork (leaf 72018481422339) (.fork (leaf 138005018534011) (leaf 97318389293101))) (.fork (leaf 125908377215173) (.fork (leaf 117110136348821) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 112707257475149) (.fork (leaf 12644987756547) (leaf 53332287234073))) (.fork (leaf 141304358904033) (.fork (leaf 62125695688749) (leaf 86322064891931)))) (.fork (.fork (leaf 46173003905) (.fork (leaf 443777786579) (leaf 124806046703747))) (.fork (leaf 58039191) (.fork (leaf 66524279119897) (leaf 53762445))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440525) (.fork (leaf 138005287166179) (leaf 123705863938201))) (.fork (leaf 57629541) (.fork (leaf 4506057) (leaf 464584073995)))) (.fork (.fork (leaf 47380054034) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 137997098901595) (leaf 58384705))))) (.fork (.fork (.fork (leaf 72020360585219) (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991))) (.fork (leaf 633) (.fork (leaf 110512261243017) (leaf 437468783299)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))) (.fork (leaf 99517815234611) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917))) (.fork (leaf 56515293) (.fork (leaf 1105924) (leaf 54499815)))) (.fork (.fork (leaf 931005867666333557036501762104) (.fork (leaf 7129) (leaf 53332287348761))) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 70926889590881) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 657) (leaf 473711993635))) (.fork (leaf 585) (.fork (leaf 109410601984131) (leaf 112705378295877)))) (.fork (.fork (leaf 56924943) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852))) (.fork (leaf 4555257) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,984185451737702101558333459,984185451792022408108281879,120139825651606370488345,955101107435453978611775,127596536630518583371,116292382422731106390092,8451416384296620163979120719,8451416384296690532723298385,559878120757257931113495510918467697,8212023098997335974059544714,8151540208415268605921169547,3822993396831870252159535779980,4476647504438383016675815592077,36775956622,38386765967,40534511760,41071448209,43219194002,49125494931,51273240724,51810177173,52884050070,53420986519,53957922968,54494859417,55568732314,56105668763,57179541660,57716478109,58253414558,59327287455,59864223904,60401160353,62548906146,64159715491,64696651940,66307461285,66844397734,68992143527,1901354979498,1907260625067,8451390126077147916300030143,127989809984170758337,15624128417435867,15575371702440156,1038482444534174224814303,8451416384314775299976958213,303476245283290184458277164,4390452890095668808308083334458806210863,1761687081267,146312696116,170726461749,145238757686,147384996151,162678575416,133426352441,121467608145554379072,117432083801528930629,121503834853592469836,252573684006177816238196290913606439245,35857699718249018569351539378013108458066255,300707184748429214412074588965376953567280206167,8153984033592630577723019610,567244319581955947308330195986780532,281815158975264327168581929053797486965,148461097334,145775432056,150606221689,1840079802746,4511460428695014610265973698532470788490,4463560429863839181317792722774225162641,43812342201985809133755960339599765,15324652449206681,1797660381596,133426549150,15320253865824671,1031704150026294503215522,1798198038951,1798735696301,311057201673539447808240220712296157615,126769088193474859449,133427401147,1846523040188,1852427899326,121503641340619854271,66797251107861371433813862617539,1834710438340,306806014093868873628156406454549713856738529735,15478992077165002,1028742545615871454319053,1025495918658898573234638,1022249291701925692150223,15223485031092688,14682453367886290,145239019987,121467801659600867796,15474204284391893,15421421283807702,148459786716,123125328636371276253,15131114779873758,69235813989854400959545846600160,119089606531404501473,126764729727234609634,38682501290526603175637321275183071092642280,4721985020816235739213540194724495856108,730416145139295392617681729139864373028979547398476269,70581075010332554258768285503985,1051739546661867618931189,567179788214572678761046820105851389,1051739511868956834992639]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1060984459337259918640353590973052282654089952358077490318946051857740268152013931554927574848827429510528695517024242524769867713004783494102930067450697058813731805602735392668086165999874781391902976027039122906383055818337972661904071861517884329208175131417843126911243434767045936929629453611123328367150876960395234819238473794097578088691810543379187420670249866367827936626297059777004290440864019573901334905001381038155786090103333293543894045628369669791527195026266778621441860802808968078940112982817384265098245721045708440523002472760835801887478997264350602699574435435316468266600205732067338078790590880083042091387633924217910246937391173275605437105782440830430127977636766570166231254603683538434712342549959355309546114682483779517212137873512016812789616003299443426263687078175254373502868523230503834418954176611136996826438273880012667647429120936385862956728101277615578234262570750655620107487170873062800784762631514748730949469158768718192890534950953304669934877622894742449553377041669211230674756013210275556014161907869918130255543985584106600987207971356620655654320514800752164230421732510352285412936272015591668315439512268381289452732894948664759005989072372600188300736200238866582322512052574057662518513188531579709021041980305010979633022971022677171419853725213551533301027942407651345745326360072431708112500933704693733355793204340824114151364094322030586950388248306291274374962275947489242206821388111846451600012390087122416189164587079515649397203123526262993078904776881536949300431864556325082439662008189624528249825887454620246796029274272375499665650213359015240073716791505594079045541617873418666370030197259203671746052005014283035099350066803113939196799628031840272881831112803788561961803794855210742126109475471281308894082009918134397429343640978964086871618566297678258696744564271993785164532810804016540547906049466559211241409024870657986398049180159149224049440193295074783555875691631957039290825834231038459187372810200294910907085683938557709296996744584300906520337193987544286194074237615751940157370550915092610454609402639728688167504796674291933404896640869425505126420380836232728115388058454278345423032102281526260317818772098244107418755984294750475676524092777765072842090539260910484975886346401481168036804263156367396651915857902280170703359015013978102398032681405445274911370134343845954163206160001348382539773353055494747030415387874133609431601155278554010877733206072061183201052081513763201844256575072032561333442701396598063184285814429478235076043519063276074278524534873910990616794040461869167520600753559001040535630861962776701152723407866751425179608793046016839677149843859007233077472009815373403596530675081822728383896601183119779127442617918052929407166914419797887950268992066508999570018136963214908098423998709976179507620640412654022042350684957772569213542576900303520316865292285693374192662635355005281942881327803892542246404840608700666196675003360159307466965980966780609876024737404231001309735434923343307905887968451945488843275654145880495591625317746438559218193282614814041960439268248300959220430379428856093554812204751728820841457326007701056980946383341167334449627080428397875103743966017932563855391025941886526426137473733310212214620354608527608440480969245252075148414246)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [28558890617733658046795812816556559,148458738192,147386438161,122296565148254540309,127161046494980149793,1051739115552189626389026,8398524109233535368553402916,36097637999397633897710558602649796884927014,126372767029025149479,8371927150906203168004215336,8451413137669663191098036804,1041729071504341245629001,121503834854666342987,126764681347112178252,123918058929422537294,4971874301383395579727426818639,8451413137669733559842214480,88066000728069408861265608118170708138271052141144,20402606686,1870148244063,70581075010332608579074835452519,123763724904,225985960004830868458990729612585734761,15623750214062700,145237971572,14981562944295541,120674974606304744055,69235813991036703948119510979196,69235815202176403069772645077633,69235818830280045900932190638724,15623756119839379,54762345108,186099059372704534510309371665287582358,329669233399475295934678516137870135964,285804709538530755002259443106014761631,1038482426519775446143666,2504646386298111504377845128535401736278710,36997412994932236559293698757726909,1798197318334,576495316749756603471949587488772820,4646336825053666954309271387596708221653,37484250259842012524943799266415345,1845984662259,1038482372476579113145076,1845986104053,1857798705910,117432079554097222394,1031694024579704590013183,2308641085631612934034811810755975228691203,36843219267795362675362925625846749343093529,30506011840789485154589468643824412,8451637450077511537241461539,14836409692427044,229802758305416460281746265836758434785090446207932166250831764536407655289726,4991683760158820886944415486851,300704310042993466323935250376693369989429826436,128386078372599272326,8156659550091542019687158675,37305941472026881088036144489635938528498584,37425720865183051427175252351451920938931097,37545500258339221766314360213267903349363610,15276268031677341,37572784662473795348920734756678379382870945,36843219267795303283255259598344668337509283,8345251977951424170941322155,8318655609919902329097786284,8292059241888380487254250413,8265462873856858645410714542,8238866505825336803567178671,14735224557114290,116553446430274065331,5358039045545741793034449818549,3169205088571114717585278276535,123161357585078850488,559878120757249813249022404493906880,4338039321449963725856814863297,4337971620718603565688125330370,4393114347913570541443962825967205979079,274454940333379726998606798,148459983826,123918058931033347028,4912455596463784758257938600917,303467979844908465599124442,8451637449356935600889205723,38682441475266792854423040459743572257477596,30506536735829361033118351235912669,2069083619378608670623304015164262036444126,37970849813664483375029323816408031,36997363477330665144080504037938144,25962752096817538778953089885311969,25962742118342495460176383590798306,338973910638288843731364207213693211619,4912437462133768681051288769508,321692972949234104031969997296585806821,3307908780684086572792722691046,253902912001965149962775360427838608359,236621000826574076888484617188686304232,3644650234838908665829292250089,3486193907448908483640414966762,3486193907448872446047302980587,3644650234838872628229737812972,3644650234838908665822849799149,3307908780684086572791647114222,3723878398533908756916214698991,3367337155829698736967937299440,3486193907448908483642562450417,3486193907448908483642564023282,2773092081736095763897082582003,3486193907448908474844321944564,4120135278462438794663798772725,4991683760158784831759117456374,4991683760158820886948710454263,288462110706147077643479683010251002872,3723878398533908756920509666297,4516285765982939033117445460986,4516285765982939033116906623995,4654951976229964090230274462716,4753999269073784576075503768573,4753999269073820604872522732542,4635142516864261006841076126719]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 747854666474673640032141049685533725997377683784795282563881663725165369355062722068309650290929581812176065893250637840875369082125312042784040555768619974215080816865077183694471979361413388761985587358795010224730727097633632387479974310060883996323779831872184668116516377476489361721084485384494741408580790067765656595686399480170334048458230275721699964254634509572185770106523429348709043651233394525885539561864361452079222738272216528529928977037369688753095177725944876261183757189491529198325245727371624464854385663119096827998303146745046235252040995194926483313442133555458179477675343828557162524088952877382676732684482186565401818000023875945666166581018910255252817729513766285747645071863210143577224783863252936129455567021092471759637787671757257441956913802837930787775741263528865120093827076602423061297140678097327588385115080282126063202705696535814704243695975254057303441378051453682812300465964069861783580262897158806891238437583568201712858559390159800953759119973162763008587773838668707716980441674505000749819280745114199875768013508837688485052036149654294296431340070391252525130097005890622185445953729705266446132000202979302139236034344798976449884881146177588837861703939955781029923454443356721624174026332665358945546479995776198163036913568716515960990345801373339400005773441818550326285906886879646549180797918251134068960306931729625326676143728260288693936026334748045861594319683800114342054224792361849313612269181017516929580343465841679305005136548439226339361107427539607482542370749521406353832807937304718356846692032145401207529445406929841436160390004571836873932267664832164207630443983172669433322036435714982273827981966827588100356095171969132771948651618411525592080599116930496099222412644279926810764414199593953490441446053246525190129294053054236866631260791599892301223641371324597390482381414394582882997699221502335204731113557930519240408578605503783911313921770461677197462468732275593796986969571669737608997238042058434215033437209998196259564079993004562293444987338524369502284925456116927018600445214875931318426208331504681714264683267427274122199802753909518543512162821709957140493343952709977748146904553988321189601232532968032599985334167374782377408814508175558185734393864127988361618268060026454489842927722799217048514755757409145626847375533050248260068519977141576663800976368182341819224737190199567769709569119952818908677091855692436362200651549258629693752192509847646382953582340430978941408753489447309063583592329908973701645288746552928974394840015582773344975446448242968130950199047374376943461448850300455799237939325097153612419759192261694848082862713661940102375810196236723702652941149773959419911194913927688189592119208839206774523662413130488312795673540915609187274492476496846160076011748082520779531785198159833223895355459989183134699110350263192340318791624367540796024439816472194341702755174894008101343223981478599459806387620265470006171755662579245192311880538700016570876216972182254586928336144480799296625956842068139296093390346392798317450149262582617059930377898160510461971460634411832889799557327865749291594632560849241545401258426479971270206062371514202196231423561350813074159006681985046586807589721546613280532764838703157776213258302387199037586086296250732696368682673101665466070806144796263025659301039889089137633480307317168420299315601080894)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4991675297235325671585865274368,3723878398533872701730916668417,4338039321449963725853593113602,4753999269073820613670764811269,4912455596463820795857493038086,4912455596463820795851050587143,27585315112239720600590357585597448,8451637450077511537240413196,1762224018446,1774036620303,1810548298769,1834173502482,1881960846355,44785977091124784314196519618745365,44786076203709068153779755927016470,45435113311025921607346067968168983,44461557650050641426996599906440216,578212002633638396551788109022762009,42837697076396882880950791602770970,38803245693227757678421519636638503999542299,4736724327786593931330864671223300690972,5397653126802873961831221793822,44217990394058842542234905365320736,528804429274476887153904025895801891,7883151592712914041070687270,145236923431,145238627368,359576944572955039761373216648038552618,150606681131,150605960236,5556109451831402637018309694510,45516064608692549449367529447625776,148459918387,148458935348,5476881289317138299424765744182,44867027501375695995801217406473272,148998231097,45029286778204909359192795416761403,125539552712201344061,126332283006326477886,69235813992955435547764557419585,36962998660951939142250800645802330245305412,124314472455802131525,558093268712135992523297119877665863,127989809983096886344,8615846824533484254498001993,118693294010553799754,119053577582696928332,123125280256248845390,36843219267795729181776880734129774940722258,36843219267795768795858137866298572786439254,554523564621892117937061686239761496,554523564621893003380777224298435674,124710789224084608095,125539504332078912609,4586521565243464228630873813984763253860,125539552713275217002,4586521565253371375722615702271308928112,127125013299914675317,127989761602974454902,119053577583770801272,119089610778836276346,120710959421247788155,7991968198422224904444122237,298652494482745976801079563634654643410769646720,120711007801370219651,543652193074331871110774166021543045,36472992052585609469737219363277668569781385,3049092192575986951805936803254530428998795,2940201835161286643497656928876364601332877,2967424424514961720574726897470906058249360,2989202495997901782236382872346539223782547,3021869603222311874728866834659988972082326,4476665639506340921022762554520,2308641085631612934034369088898206199452825,304413576891686011279253352534727824540,281815159004980933183323050765439997085,281815159004980933183323050757386933406,281811264752620426047860531181550572703,3941850147122770305940413682848,25962128096456232452716146101064866,25962752021863695240988312292725924,25962752021863695186934120842269862,25962752021862809743218582783792296,25962752021863695240988311486993578,40729594281769365617581106337092780,40729594281769217737377141439009965,4021087981043735693349764666542,4912454387537766925862673224880,366884777219143264779677210175932830898,368214005214928180652581017236213175476,366887698529965036138594132706239288502,372204610513104699630209360947360666808,364229242538395204392786518585678599354,362232479233896059224513885464951624895,362235400544717830583430807995258082498,372866303200175386207744341947194381512,2880264941820453903744174012501749903201486,212681753306747125441132805437084669137,730416145139295399929084812394907570286338637953078483,2415138503568797123300156375487968160852983867872473,294816733641491485210642927608715546105976296671,2447661063330048512720323292452462393105862191322344,2407469768303428076839559611747699690166747995935983,8533844406189608695457748212,576495772311708179106422151288788213,166461458640625722376694574894843735766305676959676283065596,35977479111405188908490647816289843171923198,1051738321682768973370630,2554350861391875654152300898329884454935702467024143,7879800040531506121725285649,8151553195445514046972728595,8151546701687201374277571865,306725816185460810574775086749248808765686125852,4601143073197098295116248308012542858526,8615847119681389467405227297,317876188716927786579346616863273541070505809186,291121621600943313329662244648699139365,68344497162750221343874805241128,29856974733472189069246165476152618,317876058045839865010221306329915910777189340459,308643173885844374620440953345312736677868967212,8534839054684247048303482162,1051739150345100408493364,547040583436076360967137284302411064,28558900526089675608296515823441209,572681550304903623136531133438465347,70580908382810644895949970019654,4722649634814009722271933780220228703560,40242836246231324307301269732037961,40242836246231324307301269463536970,40242687687381390667784776989447500,559878120758468183801602772959040850,536106215576454146595586630656038228,38944752140167004341403877785998678,212686864563100137711684613937781183831,559878120776602071095822210579633496,281816538684202956582497904739791148377,317876188716927786579340570610501642094374196571,8425041082045989695397926236,38133366595321380386980485113419102,2308629782568823617723482925987616550819167,8424816769656296485252339040,8478009210553350222332925283,1524523496734281910753966033175368958055782,1038482426519775445095787,20712726762441422581015144686837193085393253931275097456,96058703042303266076027422961431149102593137770549013321733362375824757,771894695271937914951009413062589739153632952845792491524132596369028388216,4731071568880861738203824002667212779290595591323363283874087579899299774123203303622777423442407953671993937370208638386,6261846796260381300848203683191050209544562711325689638451310169923404479698362,8606913459678463981405297135142137143607442903717494507367768843054825617867549746124934263652753326394550743463990757,44866938403547513268572036190737895,4601143073197098299838614790882188072424,3476801985232361085493785009534683121486583291892428431833015497696225006119937348171044347,1327891277150891605292489407114772894774214944134102120893879807]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 49713076347004800456564869863411697086016690361154116535750032989268094388508402972254108022926858505806782826477912200748837206094923724643095720928380854687914601993400900991357151881796333001237606407659216015251991016047447970842608496882018446299854342578925379516617841855338528853200032920842244856763001098305979434807668578106689747960632280777353028150497549028297193052899410607650278589788181923967940891900312448230350612668511840929056549576913490088200029987763257471564160690553136314159549637352998606499704909016254849127575881546293946243626081917622185059638293870049335723867666795266589942220074569494806902905975357281133987222813099733028485656146726581458063621136005260361412445620071269917601674889954011129521806605594943862483551856902742875605473356845402802809034529916041479081386200565032734456629412240379351927932311807630868310213284937210820718125880728700570696132832725173169778166011472241095406094223286974421611110756016765157349362153076423238749083304181506218923605899302249055665169497154059698168690682173396332248028556907681736238113021078446161966178102685002621521886408378368076830265143481572482976334169663486008133596332412489655128889695920458526821975330511813532869751251133104397298527025235318930371829257578389399906152072112821919733096678677175789889845202625572836042427305978991882319208103223408260733778739394681321644285126555581546234571519788406535182619941329255019791415307492639926975916346484898448020710015004811787323614095114532609061843890155113918511488284968141907734438317169706304718422789546326537913910157443508427460850917975907688599239513986182024120234084483847250767113077829055722054339559420790513335530165948001644243210444662432049777963724165034261887076034126235891031529434982722182773702267586186651453454764078698937540625592147382325543609146237697358897724280318865879087321721572115839465599122168404659822283472041568958240650786470975777804207278636915060577488034335344974797816179751338291056176492076834359273236995805252233197307260539002672312294907752510632611436389935419026119975556543066366809326431358754457661996338767495128649314586104867044765320987365812895014142603165372344055259032010882721312839290625395840679989769872888461961681499485004940915912052541043974427543386363157224329516158742258397221286743757739633551248692269230398828120969956191586570435530177028017883100739939123029562015127259557851208733266254439932936351762360366437010356349395871392018465734096532890582071529285095780996817237293463826000985066040140372630486970944354306429593672417482962537574387363978088802121492889002036522232688140999269351051424925488514083824351767802287390056026573164763262150189854626424184435303280778805853809148240950989511430077664450260332394852498494583307796709007833877223848275099538168216300831020036599347719743161528087105430904301492268264543432591734582620414747413175627434819388360234373570798295726596350175782430779825348904497663412988673749206403059859159857108157874518210375690137077462680349698776949119721259294075599314486991982690610571474226364900280281957885111115416372928615741058566716915770876052107724384396822706682199782931296488887954829116141857517790115467206082541582535214044522227706839541656302103241571603676981449451154517453985488277692395388397019110891354707466279300900460391992307400304095726611818044976857273005401225186273115728794503011967973304713613070162476142582)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4482691348861447499631096559309519951427,558077341935084575824410840937567822,367549959491002583521650454820613822032,529029348126754341461529853692057190,528966688551307135570590763212445287,2504638410930255651633488937574980466611853,124710547331526497968,48651493721894339563218899310769586215209706002783561197141795090611265320014419652,223578790730500104735202089164104766157073440199971674702416615811206763951957027355456125494466268,36723439874639132944116151736528685927077597,36483881088327079470349624587129402717738719,37692564055630341990399714064117582786500324,2504638410930206119524807686988434405168914,2532094847450240589978104861821882404958826597942463450640524841526826542622247652035024757089959419470634477744847689587,1041729107541934894618484,25962752021862366913267822138201974,1048517509358860717889399,576495772315336434556851234006439800,165382180722250952782516611217998242064680360006034920413052,38803245693227757678421519348375142498998141,8507248038050141200851736447,38803245693227757678420338630653635521320833,29856974723800044138110248872810370,4646863663891627600460940204167673255812,161562561265188049743602172813431051045475547460281850501010,174235018351640168589523038835867598441484093300602265671571,37403100767231881279788628933220244,2493271651996415118597386862698650785583873505308535615691024471639163949858904025236005463599146570716556436321812394042536243251518082488259,36161328076732420037564197909996247403716550711871160676832928696218656032452220876607109778299993763194957200576547328910886042703849,1040699672010898053793916819371918385858013930348398481605854637709141183171713881023741446928245465014248668403696,6442124100003700375909404587416276036452056573409852194281259102120864622502755475740561645533190802368843696494600198339221404574179419654567051651154318489512512165887]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 357309449366110765311449810330089050773027233537025183005748796132666283518408671960793578871444334550036186734392924720007965730844928229387390407798686289613829017491973201391389142924206747711912111679046133550284709352872020241026962393156654454285624157011470374051745556709567152985506932502980413654062592223582555362862028737942915836388640022588729530084538248115066029262765026450208421089870715240826774721771090289048874488701236792783482842214251791264907442090179084749011289655973775447963545708254942396706593149438445310994901348172065600704142653600806234498033179611147064750036011657460293888805237907179253272581503696011664103896359911413294478361243385305480244312843867774148751317134236308195988305209480962966782699294076584185785973039676618425869969275190065077736104783008397850763892194083386021667745151556280475986656038311765140775456780041948224223431035755808966643990102142139518793021644991241655378962635041845668424882953941503208386848643729122115633048332718459094872952358536921599770127930117734433708277558692046147228415986876163993852633085291210814694182468019464306307184318470498586186728079908252404633203199292396191358354396413699242834894581047898225986211722962221890758647725177118489206033277199078910525334127849721901808436505079503382066254361633241981653595904459766066412289213663367686670345137105854015762236495266390996003659790493349619985631535482013357754324658989067203036446405647747810236379224200453802120970930158895609530527165527322433419404556333940875137618496511797300450210061017427484681963987527954405546893104376767996616254727768813087849433774428040485957970918198245509117620608326665057254047234672346711903175878166395089493471820215017338736903908144448904650105433784160040807561567385449604005140574833398294759735041589246671828163241847036894159757741624383138646778068055312297807864869619999275202910630943264279498827540751185480954027235198720892745449216591918717384165485303275519900202575341037357059108317470376390906577808190266507988507626432485477395296737369079259012712723494892521860887677344363973932584909505773479198862371103920911520609591888303146175773865547717615060887645091077520357605162889276350333483855122423896829847544530711417065539447616274554989620929139675609775330831517217980804944764239489886849651555832034846810791853675600598541380864870429542106465802466270657576793086862146403589318044651212245609655511255762627252542855549491663311981383224036224940054586511453493668541096735167756623873942904125742505111908512219107245306027216001143159242750791449972147832473328897241209570164608902080377984108612960710928688871315639931596773592921737577000818977968509975427265943979309509655601190439944656089338695881810163765875346766009252277830059935034215026617450790051162439159610730215795995462392)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [19721992341941900603467062111014530974938957374063482943,1892800473958181191873205576791639642598508799794113164051341431656790972906594486592271147491943094458,1390563038001208061875353854538484754708314532628951007647340800,329669314529093158654852810641228863745,309093609307890697018878427125594495411778198570250050012446071812567288754975631779436842501841767542882781379008771,25962752021862366913267822138005765,70525861483128243869978181959776137551746450647865223546478418091273038155859341626674756196272225684459130065226836318489,308768000409546273563686321702556813418220591389,1431755165197554385413604745674583447453058269855592898421496094,4722649634814009722271933780220229753121,69832011851404886664868614299430449125842140268601980706935513195216162507306779900916413455930843617763876514354128066924,225978901399467791160198382917081766253,570911811031784087796875900380322161,38803245692984348953718776664379711219472756,570911811031785120832558426624694646,572128881535069460159662629373883166405241506167914736548586159896847154686949645764388862088464981301196228868117007297517950,4736724327756878534389210805982197094789,118693197253530556806,572063841086708831558603688340934239238898813080387425951215724095210803167068228871231233260212556629479291881767867538053518,11374735896390822939866802285159752443698977175,2513356829884439656089631496807677618883358725347738,51428221709605346324418068808339439486266380314319786287667614,69832011851404886664868614299430449125842140268601980706935513195216162495979606961050043880486796814490177237894759029158,93547211872566346766082694787761978230197593414062,1390769912639260629944056021664563832605643138072307422810184123,38390554511962725937142609961589521279957541485068590970422672155133679453978554454533656120784755186650202347327466837795800893987302,71898182663921089384379607212660862630410093466128451762065749029747509833340016581109954825845086893462706959824729414125,314531678001074777904233887072117459930178889221802645430089624666471051588429270264333784048460872320059701615329101417966825688856107519]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 550932106098900389865658140054356804055395643128067050570753036811450340833333716329297923810369267571247133859783177888769787306259836747904888459020021974090600581033393275631171290846966942485913519871812199691936742147965440352199986703932912263892085896921159123284841948385557269308447980840103897412847557846463831360430995734194881624887436155533617566736807132599689666990146546872676881874764436472181923576644733584179887729470989252831028337946323561539828033761016052968470340043496096201989585413223376821405030947937365977666697922442939304164758652184647774698474789676151845989117125115418007593881619505462477100460391511452012484168226722492986610522973269402833070004827123488212000132883294315810598452598239665176356442529432676472490860487341017769719543609017043757862594910397706624384167248826710832566195379402439747409573034460146164905123488014817936571907723165095250338085198450050437474736757300015747567147900671271486189629535318145283225368932452953291608959161812058621657960014202629519019618895203297460944138341622865564957418417689760078659670402814975508082278818930496006654269733245189651718321990209439614929979237532127053992442486390039251486455254722204160847563875214492911186215007510371381801512113014292529329651946716027381828976226474683000464356799807575538810409229929845761349368332535540384369028336818642858851420648964858732530105057938891135326425113518002569625659219969789193607464553712411517562431253900600866004935764526143243447448954647674432524651583397118068710181894334498492948994296946540533608009614241418600124227498280133989445014488234967514091644680672882635421977195167641025950244040509947278426469064111925831231200870582889742821576670028317474513985285378138333560196221301616875916845270781301375284601888641157138513309467089053927339836196982068659463562041813157975921235655217778587307170560231712958704304114994982281344709611615411895973588421654470549165100376376434493573655826593383722388607408095060639349812080283290705381641868346494963732499166551641414443458408190623507833583953651241853795086331595208467843449884764947910159805099335537080108089768735357478312903230684870266236641390684676898366024114421287314409739133174067896029656995798518897848497304444866678643870709701620926065503890859866201627470318835188555979883767063397609239896528687260318198562672832973347147448038456023087107123364446903520746209090359710325662690706068020625804872042358211978807643658095735603413108793442975120925552328110439388860303247103026749438620583753509174626575278505359292850075136345279703242595638440199475917242392500692199356369636400811706115831568297649062993960130502429914469299373776639950463290734906122925202539397784061816515454015721585787214787013024577934612660100426190181408549194096581044466767469204064832714612116268919292935123408722698745086602813522841224)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [570911751599765191739505286534175428,38803245692984348947671785824559403101493957,69691377136631531492494957648586,2447661063330048514262043952546738483290726034414286,4605853696285049572868323730291462912847346474456231158497547988902762775995583467437355744674654809067985619,64551321932919541884503837481686,92449122890397352930794308476276169357866535066350,3021869602897763608088399082635996689439472,2967403818965572450595652318522077415840508,281812643986190080376190481306280532737,93181479624086525072266518985502425282892467149571,2314082280026759870725047651201911092255499,8615833542823565050775149325,7991961705168310958681955087,7879800040531506121725287184,20455294575261881711633727403518150045616911651201719062,86238410063006605020699875495496520459366093429551,69909260629505039908664060517177,29856974723800339592255804840254277,3169205088866370713557492833096,366887130226279150138436812913452686156,2706051673344568256187119982858911325821774,4736724327786591513478630894235364531023,165382048998206335135364971609241848020953882236957311736658,776974380583163516088733564497262921620304194676524334464707168881768242008,2480176932252467286317821614111036920623559579114389,3644650234838350151290476469147,4736722380605930410362078749169836006301,25962752060549764136457824438623134,1048517509090578806643615,766338759793916995195297696270913834044454679795047328,4736724327756878534389499069343697640353,40242836246230734317731287641004962,24309140885626566414948164072607541318466509731,6384875891277244157182629979056646619256143641889200741713403657137677249125284,8424813521750158885031615397,3049098840014228273622048099685781098830758,2983764625565408088637080175058881602231207,3005542697048348150298736149934514767764392,294861819739838462522136232408416837793989106601,786912895322540923581836032816990975786353703560964087347284237501270694827,6364974125912620489427053076213611370006843232601136818305952746320815183731628,307796251955655624590785868737170799366794746797,37572784662474458887204366086505833429834673,38312214258677607993025849657743033727032242,570911811031785120832593610996784053,281811264752620426047860531155779754934,25962752089563983969351706162404279,29856974723800044570451421764787128,27585315107403574456169878897957817,34401264525766285732600836907080635,3169280052007283877461758483389,127005341597066001170947714346877981320411587197293669525286876514745568383730561025178298721009733675778153406,127812653109894506343034723302024315923571978073480904480842507786209765236113707677618945251704497917445381055,3644646609242095474844290685888,52814846235583993135026692111910993213054340770611586204590666941849369943063239618,2521466940747445184735869475533181681845990113254345,720103990685608266119467596070149369406626968710354736491299895044632320970,2341312180540010392155246969108659447471052,1038482426398829167844301,15239647180803972224047824420572754181593951362602419434336258625478070812870046751694,3169281252668782003083959245775,291121621600943313329644225852143147984,38803245692984348947674147368148181741640657,4912455596463226243725028269010,29856974733472189069246165207653331,126764632968600558548,69017936546041208619382311558101,37159860451945310204281440874634198,3169243775968373949579543354327,4912455596463262281318677257177,3451289536471531934941834009593263520082806209011437215999929552313307,8497326630018140502292584657010878869118554539831022700739671066117211536620644000869860887667320025383842891480275939,1418091169582039409928548639903269593411019219286009037665967077,28558900521253972311823613499907047,11247115250914162647683780910465910650196895741791099633777140079595,8533844848983805534306933741,11355677373493124331369267107921610742769897862898799332989686619120,1071090330323859848215728734601306007206228633678776764983104483333120217264089508298292849657697874935739045747697,570896698239230686653231712162651122,8691662554417304403827118867414289619308828537544232145541873294494210274823044197295240642099667674284848697628007415,1071090330341788469234082512950019521769432158042233026401009216317799895482780755524733942421835742433246410021884,37692564056685344243543136012555587329039359]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 23802079943681874903959266724131399431802796760998697700266394589337736292500810612910375105820194434720171005508814993255731785934908278239918285735380178412062541272009153626765999170420461377562757579029784489561575978750458360355345838116214318216498166818967043256422629489425039870994223868737884203770912123131894366556259863564590647681759779312584485014116376062213377901210334057811761535797713125757147568396406707790294621696183187748994931528932782265177520182656082524865634855952217363717795371174683240471351130106072013561681565338342407700019362593511829411769062159549369675053939077849861731628429779628902331717918730089303388209371783807508952203576805208996421419039147130643261935225254215789473451042791736270268009438980792642136463914281633704591285597896409954516162564749819921097983624296829229087299553995160053852893030867011816886641688519637098834913631238538599046973751285038627309716573653786762784892228368473651031680155659593482490094236962899115031120407434103905367255150830244935151647252967314183726790838041209221751899594293307678143961629181865702985601388562944581823671672734718541775221896977149009382154219482403169278408951071294329162917610427910407931959198193933247871071819323100494296188326429821127698841423599686057580232963904872953363860178718808939494588456311943776188844040578704115630690300685911697806170460989354711825653408447185086197055351036313316471214342515466680116540704967107047244878564434267051987122400356228500762040686267286251700930211333782144212030328312337017716923163119341881478770908361228512388769202047973052119818590354566429121863439840451322459314266237848152212411425824047129794128853130352118031115851437827949964548249173146509258983680181516051376424726925272291709871449086339195797825647246453768101092891764119756522335306762029309231698342808370253526865344509875192265759956148157784182305241665097316437698015382186346139249553667654222660253792619635597302495492903951485122373609617458779973910906491941937458738036253001016337929739412316320644646899297037930305329198528463196703452802677534878716315920238451775750029913597365371052315860242297558243396739099840671744700598248841119867815718940457392887714916180504600429563464942585047865965886534596199817386520869859009227479525444873381484032993513394868109455268216049717747009655014874879026543352977564312737777785213256633207982062113402137841007859367542766063582680570745324005086177762471330658767093607285502017070241724588208420198926500986132340251865438468177767727802940318699183826532546009005259559343032449168804231014548888253003586925363494143751151502849236547625919763057965559998431752123081981784932629494296984213683675508751016361420599080780571801995070613497041419605735987372934068976162575211036805116711976194148641853035811737692098932770769195001380172201942002166573069657304533105053288325350424766150416075212101295018909612023086836044478451153679613735541130397604498448466828403706722606517825429200130383261849627973051417725657754477011090275077464362276153934365612375519517577157397485510056173158718873128640625648590601307977269155104355505031473027586477998270254252450054364787711806265709544243098265390498745108198297875564897532621793726383113163888793815014457347633)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2532110859325073084756642514098715195886295492742038679207543682356184811436335978244898486518218255165796656075178613760,35988370805846039424397040629615029360106497,35988370805846039424397040629615029360106498,26444770846456341923140146784889369045388531539223880679202780587639507492503134344974744319788334554945571309629239715798041,3432042894066666027194764657929081310588674128104082938544743410525936649757964251808504861,528966688551307135570590763212446756,1027320322086601320193886015797769775078980354357936036771403948231225360352544363408241984593251749435120042482726,2415138681991098246845586862962186038428935575936050,1041729053478947349437496,130748331338361797877896574048010987207791581259616304319226621500625026517506968231948568999685458796235299916,25962752060549764136457824438819917,528966688551307135570590763212446798,690804152284005000689127973310799895003906265287355207263346157067944113193596272729611731948244663753292657522220111,2967427747260402916223941404964564476468305,24309140885626566414948165253199162035877813330,2308629783948007657686096020698923003026515,44136910331282511389182649236364372,8359164087264713810552825083029176884180530888650522810466844065742662653533120438676668996352835941238203155459710039,671103149185807761082988453260728088101366395652122483929372010365821252307847667423904598820802205932889343527066712,68258453331945768482991678156851578197758287884574304491403896881069154857424877617698528176723001386620807274427301600345,8415808078533438015028314241415329997447007062900212013231341143910198152052710254969146164335894526476590540247899226,309093609839982375928575017820299589594681942119363891995780934199888813177047976307511411447970930975327099969182811,68258453331945841874947389839139949744026937551356409981483550266065114461729239636561465926440544459930789818105203891292,666177898411258451181453573248210136375731428243314303095878473690290537086410516097477815538941591477788515028278365,680953650734906380886058213285763991552636330469738845596359083716882682750721970076758165384523434843091000524643422,68934276542226106410094063721428520391175850882616020048911787278581931515092537560972412008717189117737460023764327701599,8358188295563643191270784392725735985718656234493044305291751486261417711854275720791325958290532176396799886147820640,40242836246231324685605836648914018,200601983772383734989459049751810835769408929307747,40891863462119040783928672781081701,309093609179439094669734323550714386272487872635730926439137336947938580317828642319526790002195342352830607912967272,69610099755814238225425390417845648106797257662130894818501178287138757561186954689227461706882884323157050238941664484466,8497326629963096535508822940732219167631304453251905140999632319147509404475357851843737252273639580109199875002965116,69610103450203569577097540602982309852553762411714219310339941415571748523855936852970371216509968909144617037080989637765,570245997723576787499538037593402209246917406129322968854096826525047375055230347056975635219843883020468554296565471696231559,921533980321584991876333529539630985231092614871946342776469298316,24309206231140994731761874490338397657021389966,1037271317134167057557229362882350972611243219391101701782181679583436161814383850840595550227428930656685296557199,1037271317167763228689896426040712606819769883562926384240701422606935998328840728908297964408142093055759403293840,8497326630330056314067234382589950510879638363779355539266557298996408355908806226195262965464317195431425674217364630,37731153464286998861051553167811814730528304765103872856340006951652569494554460708759586755673540431055190858904,536106255190535403727764223521037466,4333295112612308054594315580825606921371,25962752079892577304348280902130845,212686864563100137416446630164515626142,24309140885626566414948165253271219629915741343,4209276636240164724941923818657,129500668091263198975580287480966651911998249905508759387913373171998540472914832496358478906793550422749584547,183437992320896606463027765201249770146413596056746,309096766574868798766152030255488949708889140520353698376894332634319107589312282551560970114748882165007800869166319,4753999269073784558470430498032,1860308493750484890630837941964447531932855390942678044661936141902046474172210417,532536392641549829565205479438785778,309096766336257590744261775308871345642440791766109903637815023369540596047463744846184760766281875564366671764364531,543245504912277911549049628117802248,28558900526089675536214732529704203,30506011840789780194377462024150340,1414231471745962962198852128102155474404503736802227099806714193962470550510367131774054478473219117018435112604150293511553601871192,309096766336257590744195017560881497375115089680355130315699071541441316751043258938893761855981023501429557721931227,440734063909858932323422279176149264086340615053467003992747900559977674862510197927378828250183206987110767230356821817108064697113788449999226488560700522164494286704345193983]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 44733929545663972765754191123020248998144934314884991713889971224927565520231953421104277946962462379898678692625857257993411872326884491707301586787591727890531526034906957559723359150602834411309625050330823468548311821561377724337525811066215203165320061639763681865306172431004793533122285346420185774829575298339808819588993547876993909054679868403693134849315714887474107720606979132308000305929266001994579181232422301212531671616850596118835393163148321065682958921160652304206789279915719782882401421865107309631106762830232301757042550286556006417615241853440342008400300198358814286223924784723459607651283250752278182636215333829677509672760311598440442629608745670739778913761230496262770628982304258196066151034180908860797185781126351230390467935786705984944975778178567040544826324319776255510669835377108445419912486019639881424869275053138868330239979124113129073219305931177002416510430617430806149477732627711666814867445459142146843885619497170387978392504774199997137168602436775397269667742153418018043353097836442858086385763546607354412747990185686352912820179774588443153773480169848606749765832853006233890280573861083605798672826103521345900951101019600735515079588058380830542618847451539558066096979035586139497194686791877764987867007384577394517960276199405276074961862711424011914829813037176501610711603376115815622443541907431949584916151103523510382321518986720654708340363542823853066666757414592594641312611609980759212325936510757354556264316747773623044366286732233314054241471536094903023890347209426598764726642659835060495247315762858358772220611910844211850174935676988755661831493236034914573177515367163733595108015943298606092521742412564557359440263716293606839340502329794598478407569376968105499699702499116216931491802525028006138237922389785566141681657228696158826960049736721396707103148878842082172376529741926781344018394206719444732964947782391942683711253571280214897257836806579998982174753127350872517290907861817941802825794291716828592514551432473114961248512342777872847644659087342851278356746803345162372916920764493443383175847089457817328489103888120430412577260075045112270422001352143938690126722627079293264533925535866054632112422266683952065663049613624127386944172664411317080259307673966891161621433810932210344987372073138248469087077303149189311102740566403759262334721770977878576068021824631913250470564142138899747319923478964744281523309431530252531611619167826215870895362056218324980862592332185210160112224027274204978267130463537120026360047355503537943877614681055563333966480083683965177352983033143128359548308059473824881672835118904752204360404775926575367334265873578001716166838648871716911654005940210941442491612240178260290190198723883060355084346129311396296822590695408083124335926559710187030959839074409786183509255132686075228704227053121936600921751141440787990855921369497838896502150536043219755656071808807086912405494517566469438711643469909844735618211617413985267962443414818574054574652245144267681529)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [37731538859406444182640993354599777337755959669900779360073963838947349026922892764491924684202382069838641208941,1860289489543388732816414554899425695880546624255786376012197837988149323578318566,24621416663920423584484299976771252827415486290,82973918217928351246420226230851053083207687409630393388126186816675968972879735943012015869531841008062313897897,69691372300930018442830211555242,8589247504806682855256203179,8747283257500203055879217844430654456960432798399171406438864782044824583517388213635482108106315501700224735533703084,69691377136633296910143003402157,69691375925493147428529279967150,38313243082525698025324901408893797280096175,38313243082525767351176027209803820805758896,38313239094111395236626066630860337257160625,2592645887387374839714799020411600874260346701865719211618441689277257029482141279677982541910829148340588775046809493426,38313243082525767351178093281168873294503859,37731447119461804579780528921460415827364101178956715101904536653262525450597723511237573887212246553643716812724,37731153464286998861051555654488720011872844163227613421661178970837267503914463278115939154282204970961351057393,227086119396435039315458257691810303965266257657796063045605501644970928480251,5578372307572602285954258118555866853664166195464248811628488586809279326449716538625717415727794716485215340923017338879]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 372994599881912222390020710635151429863520660406445683558527943261125361138767573605443128900226312877136689431427169432581215801490617736219868249268994821242299336757907361341925814754241775555979624743993701288288889438037758104026712266515287763506048349189162043956683580679010696837517159056290539441598555367214908206947472269666026839384538157600498260745826626700088859431590249079963840654262208732730264003596856443261415936825597912187812221229839820860868981643236992975344143338582945204232001817628758864250435979079586712384155687088619303243455613662008448986208099134096843978020809155482763381060494817417741840485463702316142559805180685051089131471749888931918585776524702364824768473363060930457640387248977204350330418940324311781220983569213593383426912708809462558059435876278533051359273516311422430838848537744347200268516014725033414681685285772034395273646162802381789000596489152974362550782608333612614155936732069055196192790486912239731097658965911071283136033787654172640292626314523752302454695383645090283354294308116260071732202373543385467286300705407935653702392330823286491235876976328276615278868654001006923809506667269322354018299363387019599826134773582058606802196098674196252800789200148128009741395457011102488219698579666650244080096630163383511936471670937431199956646244119449052926152305135910543858914009541136041235495241286336643408723450866322546963552289366443417028435481383444296312053568400447146068622423911986642063900116997226283292704740813306147310884873513729693625909215795526021399968576281017531260798591292089428614281126598963827683627364994670582579180984999923277093727944673393452085873278461806480068837181470754262256168836994521904848211591921626140604705109027504132360139747455730935903634989358840528704987540991708773936216943694009691885682600674339138650984193172188223806902603505354638749902071941429612544955225426649076413267987911853434270865271131391881253101519425463699932542577596954198648498046915933303628463495087445776157486821078536483125617783080047763099797865328423390606985968556742187424515993003471194342029793862217124561501778361905934026013507966525056891872621966270594036718711840345695207987933172208525049881961378039844584074522519261072517344219579528260870472981070909279178278624848930462363782618272898853174418963160300479398573434086787924567089696502954605035869781312564969099122118073802835479304700886976376715045341686019691973034006538526334125295002456828327899059770148574362452624021933726757153948200204813707906264803912514036288899352381288614751653193761371025859367768286820641784790590154358237674730626378788525466325052742981356890954315620364560432709110600553206920398338007147086552851172090582383243000237709112666509515506254163767029382667987524680058780647234950635139395331766036370075284931017313928)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [570911791224741243513593725497483321,8415804771785481469471129373026649718060472517939183150316963188044510234702402893600457767447704800722256671283454010,528966688551307135570590763212447811,1037271317134167057557229362882350972611243219391101701782181679583436161814383850840595550227428930656685296558162,2308629783948007657686391240668293463547988,81921771140845673960325738923185880668029154999374969161922828670220561526778958541807616056332045322808406941789,1037271317149845270752473992356253068575222329337953220262824226327736085521130393938856676845095073109586546368608,51357209729990108810055930677707567423478309890745608008867953102818951985166065893682240598888765045121305038216274451798588639297118751390469955100773,2706085572309274689532806897112491807219818,66682525770471857145949125827610971836040399922573620131452643114665393697141722493342210472398409266150279254865705279668,70296009876373499600470063131546166933932052449696302375137883993762118127702711723484245297759613064051993371448839348409,309095563882455210541582338144329142905057460726964019718592482407412439970108919240364876796974670316468917860671676,5527938973809995756627547400711074263715116145172161407405372094155270227059481105165770278354433576704925841926110945472,1037271317134167057557229362882350972611243219391101701782181679583436161814383850840595550227428930656685296558288,8139014636096198899285250272239083038426514171360283931220925696321468056290280324121895852012744381789178636470952145,169926008682021927325485675604352113469061984963465943739657437827744754600843914907478997697421188490206795375509316906929725651,169926008682021927325485675604352113469061984963465943739657437824452941992647465110631274539031978410882548412004075063805583572,169926008682021927325485675604352113469061984963465943739657437827744754576312006690078983885192850002149281244768126186920452309,169926008682021927325485675604352113469061984963465939215755821586403227571216121100293317494673832493571355033410513838534664406,169926008682021927325485675604352113469061984963465943739657545680697066600017000903054657535371710435757430590102337396569907417,20742920981692129800474325635296888851203855586360588835407415244225421895558924209380443005729951983159134833352196233470170,2532094846397965063534463578527452252344220652631907816822190627603266096042783326871104972559092581181406613252851474651,169926008682021927325485675604352113469061984963465943739657545677403647053776295038934667076695995601200326856169352072475549916,2532094846397965063534463578527452252344220652631907816822190627603266096042649495175330187424068680444773601413368488157,2532094846397965063534463578527452252344220652631907816822190627603266093850397039178975810118541431370349071929469673694,20742920981692129800474325635296888851203855586360588835407415243823662852588881217872522266897300995298119424460285982908640,20742920981692129800474325635296888851203855586360588835407415243221183697611669678154034297684990925994882383669060849213666,1067908091873943696926281319883423371419824269383448407624453209411195008059937148438480134525415270494994836857059,298786750894780988009984323317946690468871774436,547204605563699885962787461979283685,8139963673200166560426390805509169408262358975182961599796414586222798131209286269102461444630134183509267343646761190,81921771140845673960325738923185880668029154999374969161922828670220561526778958541807616056332045322808406941927,8414828679470987132622154327715971858122926705632486307696843995305026547515814588290475688928251890075295223457620200,169926008682021927325485675604352113469061984963465943740099284406837124604987522600404567225429098810100759078171574481379762409,5648984399621197065410700200755556275379114255559821681380764446303368804484398081358160780946598578337197894217515507947,8153984328218058826672087276,2532094848803221309203368761229026037775737212366517205307972635719297860352495524037459390217620317880279014468466352365,993532060070336779697906527372934941214174093183628409572866906289241706090122109878161106284873413315060484382958,83124224943225876573005152988742021226045504464416028935724961647645052547637638064861029943505046898760757649648,2532094846397965063534463578527452252344220652631907776382273238249809819587961987678269924476330595006348572073234899186,70981927391724977256069408914789955679199253630336395212638654302333041199493075322763489506804264898966775479901970604275,8664785156279337731274098713575374385138046942250557235197566430378114771813389825207746912917601956272191400537334004,1027200766536982452852930121208506876838631878204778083239326629657127454674165136523656695125717457441726304198902,309093609179439094669734323550714386272487872635730926439137337043723205465275672455199614274958234666081437503037687,20742920981692129800474325635296888851203855586360588835407402077175831821437943168883657419884951002182079935631564596158712,8304959574147568442127809285928520791071130383378035657718448064853077091127430838537758684572464767755145098356171002,309093609179439094669734323550714386272487872635730934670677566846113510511484354953935168698912812883376733360857339,169926008682021927325485675604352113469061984963465943739657437827743750141948642798907147847420776092064486683836932680002412796,2532094846397965063534463578527452252344220652631907749419034959382767002756339546687970792071614334232868612716168847613,2532094846397965063534463578527452252344220652631907816825485654161200645904780743796952679848235409327244954431280750846,8139014636096198899285250272239083038426514171360283931220925696321458555994376229021669885634292595974377748931125506,8139014636096198899285250272239083038426514171360283931220925696321458555994376229021669885634292595974377748931125507,2532094846397965063534463578527452252344220652631907776382274242831298741348259274520026464429244740459035927940671054084,84326678745606079185684567054298161784061853929457088709527094625069543568496317587914443830678048474713108357382,570245937188548575606645029954171701609381857399932437903804004339574710584862621307615835361852289645111848860490147398000903,309093609179439094669734323550714386272487872635730934670677566846101818052370803759977076389536717166252255780905224,2532094846397965063534463578527452252344220652631907816822194243312047161764724645593306865025301797265450655331335119113,70981923697786877996087938574807704492895413794316121500841356688261731248375285148516581301690886346144793865604263158028,1392033863123123628650378654550852513538555780820713011115274614148849110757517581078298485568782539990008411055886781553197071835413,67572543208078713199558721126856338266488857099597059856839420855918957532330649473308853098457349324816375655294350500118,70296009876373499600470063131546166933932052449696302375142820306321626926916849970949320282285186486994521628640404414744,8139014636096198899285250272239083038426514171360283931220925696321458555994387121380968162571982003443676747017593113,69610099753409220474494499856355553306956536908934199382232992729016418006739283175375783727165420201751367507076479820061,69610099754611784423041633289090434166409151261903258313556315508413378295827781393591104148173806029717733194123570159902,313496047049560163957864960445401863459241555859801685933805875678890592331526860801182940167403338843267060771153416977561466007430734115,69610099752506664506342709601482866904813224348476039879537299369708173565151552149941906183768473177467627687587166134567,570245997723576787756414362073774574155750461287717843111868348602889330212910097046512924925496541846201393999886091804582185,38268674830556247156067237884168005032577251097417351429209233972279319690762778086276641204425130603144331134582192679466671764775217,37731153464286998861051558141104902060806054940138854155765379473119181194742240819644615667952955700037017510194,8664553383749368033449588062233084624945919690898564583073975931751871132030321549365179775546180181322700933598126392,559173249695300336639569017562234468303068672420711710568313243781614335505923459460380736463245700976100853224299630266786105,24487546844556111999766572959256573417166905664,121244073073698941533781332257879138925130615944502947342458053350205618118996287187306412115597097951152939330,122858696099355951877955350168171808131451397696877417253569315893134011823762580492187705176986626434487394627,35537307324328440208602873052471621,2532094846397965063534463578527452252344220652631907803342219302798683005440673951178352205568536177236446948118482755910,421299992245125909206065072940873746989299391333438172770126274895,2559985635600968554813710176632267443844306017043288217365154418044027197533867953065341244510686685147604682043512974365198057295307193033044,20742920981692129800474325635296888851203855586360588283240734388268037136011712102050856770195631899690363859129047273546073,2568159390281793333170000192634842576393718593321231313641241852582578192383945699266159778851757036840520586808738474260354199113094490333530,20742920981692129800474325635296888851203855586360588283240734387464543581974000099549286462554325477504956800655687327785309,2967419107278430314271948193896984103461214,69610107143991160283903278490086612528424298094331659241288059749178902944610907675052420749846475194829052871747509002592,69610107143991160283893162221836463617151414901232468508146300601509089542241363776650144736663639116116605930232304738801,69618038029952902173203629399027713675814516439584217737499496263094991810680699923594584883472850345432469756953625731571,313532030760912157029349589328800588600395724991493299714903551113806999851900279275587260659876506308553200842485165752474121900040233471]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 335617048795314276649210806613534002495486400443208956839976721915948920702567995253080407486045882509371189572926233077651514787727978489001594482730384017827907339062930564142100993037922467469425421782222405814123901083584102556824939937249177305932024478054441043548049174786063483678195510145678775449462658183749812253135009093946077168369707199944408817075188071759978340084463263996958524028173941473754391970412491953006606558958604881918331856424745471645695587555579586986071976926172861991969905372862300076947748287075912568788577652192473139193071943332570256777337588115608802380538147478889318155502170645578098677632193701235688138365395090454589128635189581125107093232494438005732453705920996368105978698968708129501198543762080125189053901064799359585197714978637469745420600993750221200026503898863249242930817921135546574155184717506405682863264358353372423193965201901767686581401419982335280452947536721559872239356369784062042433099038510474149011844275609310392768150966229072583991288277226148245095089809157923029701907451584490396098637071056234744611295214437701686386980732698129944031740387485492825975692935094457642879974279663911921942442720073682807555677616403260125470656503975530961523707794597133506730176334663843393300331726246309740761469276283029384647611550030117089577871467205407811450250580362083656152230125873812421993867235306153856414915436052589777931266093099127919816954539731691134009879509547636997815358361226994234607995329378092049996406265656280988709268101826347935266249915573763884497924174540368159076933114010022248475878784205790557985145145691632873347054078886908774910184958117795612591450338802148169530563278912873007455495598126946062889680707398211636444390893590133153870330461923182930894435398175869663149623779224636107075300948002763672979348507538050202629733529879174515619340886107776089663071405927754912608717982027935567513261125503190669230737539032327533700188705038846359372026010747504448935806720104292130726790221995606210375629689037930002693624231680838682970875132922058956786724870268943279627501177303070772639916950175495278786552678930607012136237163614708272672951312078215523428988272476777732685670889626564749734245472305640434927031830597567084354561061432883975426002987300153732859481084113197300968271940359374013327254078602086796560774838877485044324690249127417436440819940774843430983135563976552726665939585779916167901439293135650583524087786361895414971431900353491939872353246246411431994147995276638592617384130300173108955851082330978640915021502548749364463087145922539906162617241548232418158953508807031745244142388098897322675626992152625122662546423251826071661853051523189928705154108052606007943822210206462747330005425131849958041290196416101536980478908872437615598955746871092511830568096602913289603438108558392733736804445161874277804356778535422949716129159475311830338023305460610308766790056323855950232335339605569618719728440876150688489202828480524653591097773843289015527908794878936284436881452032029913569544438786435672426761632478799711414607746054990217584948245520831149003630503104371434005067527188020999168981281865985684775475844855938308785959329760514003216148280195540978803919618346017311168954021)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [8497327532225483433092427029032771437640553576810604065935827710145152532011749105719077934439245291191945156460913191,4763516015966881795893345315011871246568939937254965883864064680316299802754773333814312842789594474335854961768454323257078817485,316585083884869804203067964011135702049468682529661394653334927182531652564405135202333015057435289051927781678195676720887420638518682331,8497327532225499111305622273662245339736517555920550917454308352691896831935455852262176195565862957334398057710723844,81921771140845673960325738923185880668029154999374968559124842779298291197545841104308078310175705003914732610313,993532060070336779697906527372934941214174093183628409572866906289240546386032254519177481523207524772790612894475,1027200766536982452852930121208506876838631878204778083239326629657126294970075281164673070364051568899456432710417,8497327532225452066002955608429159379472306962620571879801426397514958452934175183592583777870158590565362145345774367,570245937172534595635959477055714772531095985815371863306083721369041957414049768426963172704566329067469989771356133767881561,2532094846397965063534463578527452252344220652631907749405868914153550335406032588954561674585966826112584777272330920821,313496019309999899553839734895333923106309059594538038948867713991228387644173147173799598050111726883141316047126337332039431289231745957,93547211823567016050057723370925050792959122973609,38268557044677722092572458964586502875995632528531245205376154300642814344913847455632173903524521192482430796314200778062427523752959]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 841554284836691669640996726813507639090749897920318869118252880863032677742991163579149398767078397082399343690161278557967327085874175835296238271712982695362217912828494886529496130093851155115842103627445489967915311104049839580447622316925750877653955884945122229627274821731815755991508132598188469930120082403412332910940286867933569932424199354654336778041994158696477770330974789114610860569495363505108833785767485827711235026386999614128729922438125522887433427450956797550799471339496965927159275433053520176974925599896277548574413012896226310394229046163225539515261743196689138924393214237933884632535759419627592518663049422112558881978365393618036881267955969670991921790112639955102009281671136298963234043091100519761788589597136095513595900682540522740060168031098690964345936019714277944051011489718276428950287871304476361852934463399750741771400127746943891430932420961705785934382922522700527392623422384268102844107993782534339369857771857710659723701600674440013708069966958686528224837184762790594159275306132874718151125452019222403187678847901700574248714399762809782244887526985929891863847624134958902767309738237882698031261577411828494778984634513994778499009152649575611043088870579248344528491584479969738815649650708603460130492282362671837188600630711687648073651833459381240681877856011448585919881112232285739704708226514981266961724096032126608601674706639443673143622566423736009032225036360303638860451261162773850587493294475130288990818966346676503202301413430467160737675587176040962045108381171396834143658902175892837200722712767196426826237123035486845261772523713587676655950051330234268619120386418456996123674916727388542841176159461530703561429275756765248978870276138458886260688585194794730771405670959752378160404763645123238499781731675444386942855064788579978376796654301268506467466551301347180006179381588261006311330321101829233923651533983173211892030423964622378124521883771436390617841658943533426204338951187850142090502030008974133649595926379500765372338187543101071199107715697281097084846710607541893788191710021588303646265429624090342365435022076474228963071700236671616249187597709653507629218667952136065590827401823981267624281068473364097790646393186059813323488571154073935079778143371012900791882760353093391729907788190471698565524142456547505731198649306331099314266573141942574047530894499475158277883715554999653175017228111333475374757345759721842310687688222913770883890126078263235968577854535581013701564564141830382051053703156060184968273204268589166903526407717781058230581756713825686537172358462887524547492088471848834424632584718980189084944149668053063013541333022608765818468455232403351013728998359594461854908900694035471827088467727637578098777412494035314014589592642756623786424220806955338655425703088486262995274412622673885983102555215670768785900217782928305)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [4671454717367885997628473994700500839354935611392974268234393795074601251860823214039783856146546401796025731609909152785314718720,1037271317131921024469217807512510959386771811951554665922833212062781448622926630354542691076268785563029748163766,69610099755814238225421835901769848231965291819919607778597375282215511273252272414449783671227219916890734770075920868535,8497326629944690313217605745729858774769437184725130600199992423157178053851126469315216451729193097352001505026221479,8497326630201620391571790377939745208542565701645577041769768009903695403579086890025777434417615078115160643705349561,4671454717317403407449780036040415416574738315799526304203769237152537033319143355638840592763797997894484684426380690822495577599]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 295416556097982217303175244398400731112441879469389164098404412944184421066938020904365632436813125419902876990879052557490943137884683210929224180221277514984725292170003483426445781132428843424841215830328251614388907997677391338507027909206282628874140794975275015227669144000785315424630926104636274842793315863934501000755594088379643592333807991881294920020459752936576651273855598790153651015817898752939879094478716264190503678694215402712232254719604272066747927269831747644436673779058409430318500056867005843223320986053305384886112913077865359372909100530785837817638784847291980491028480909406601400193939622479924099926495168093157560717653968854329689854571855345266727846799875969997243573511893777342205808021787614050474874363762218318767379796132897608661044573603753831869274643967260152122037872156813331894795504230138049845119602169413813612242326717830337587500949383690819114500444704341526139324416306858570955262431842281760669240453624891031674259981112785586215831606059151897789904657302409719054515761044204765437485394888425112520668074067456706335310172963661339188137574144355809028676122783741841638229117862633331627962662188493162135702123498792503161036731566169479904669554878198765102366404978859493378430514868006741274759745731007162395659631051011250769281785729376919512159732348358487875831182241177169226701116271921458811483016026334569293767643989801028874769325598352163829473213360960479461818407537986368637607507179587319370857690123223437322659346317997933184292679038607726529010547859268399010563844359811307679152525504297401678081155240215679895879950634316947387678854668321710188563167885998030421292755316046469454674642202107503487618232297437679069616961495568003365250146202308002463968755029459868872588134359143434075729198050319009119511110765198709190236206702234449299880192967358119035169535185304862241723599220826867158920008600142189565920325448915011335555508440666033914553807719842249974845943861568872790786516878037589677551810165890165388213170508261815644869426287640514330418205745692205230767769749340063092027250234243576161898494915856034397124884579334745278170301719502260117123385719252917382588673669339705698148330375394146478263719101302705080828437722053423926351387110890805260335607079095983846018519014831962986401151942313942986800242910588434121410278518102005761200174543445578858696253445618926507460504757820355331503397902104692792257554771986484367641571964125167452873737969486405394690361211881647136769077368687211118986909970196205960128365449408691105703729775444067088264042173738983427234623607614004726186443196744553878892861892158096467791571846516197529901951637346254520238343768838353810694128979036113671381558851325481986900416138243092499182380164113684247641875711592324926358479926041381929967128467990499923169903300)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [562237999801143986896448629614886861004357110934017194156944855327197454626293492951323983413657129297460]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 53 s11 9728 (Replay.Compact.unpack 53 9728 81067848025245029915804510604505428783971944974555966382293092674496286033552206369526077702770634773069373066762722654931791557726936153789073837966003352515069520237432791562161913404758408423515366503257606929706374420284264006945334755942622185898906922746691434367638850147938140822326916)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345704444587155352101929110885424026619709199928780138558989075080 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))) 9780
  rw [show get s12 9780 = 3618503004345704444587155352101929110885424026619709199928780138558989075080 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345704444587155352101929110885424026619709199928780138558989075080)
    (b1 : f 1 = true)
    (b3 : f 3 = true)
    (b4 : f 4 = true)
    (b8 : f 8 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b32 : f 32 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b69 : f 69 = false)
    (b72 : f 72 = false)
    (b73 : f 73 = false)
    (b77 : f 77 = true)
    (b78 : f 78 = true)
    (b79 : f 79 = false)
    (b86 : f 86 = true)
    (b87 : f 87 = true)
    (b90 : f 90 = true)
    (b94 : f 94 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345704444587155352101929110885424026619709199928780138558989075080 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345704444587155352101929110885424026619709199928780138558989075080 : Nat).testBit z.val → z.val=3 ∨ z.val=7 ∨ z.val=9 ∨ z.val=16 ∨ z.val=25 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=65 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=138 ∨ z.val=144 ∨ z.val=146 ∨ z.val=155 ∨ z.val=157 ∨ z.val=158 ∨ z.val=173 ∨ z.val=175 ∨ z.val=181 ∨ z.val=188 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b8,b12,b13,b20,b22,b26,b32,b49,b51,b61,b65,b69,b72,b73,b77,b78,b79,b86,b87,b90,b94,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have result := Reuse27.last (plus l z d) (Reuse27.link hp orient incl fit)
  have b1 : plus l z d 1 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 0 0) (portPin (p:=z) (d:=d) (t:=l) hp 0 0 ins (by decide))
  have b3 : plus l z d 3 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 3 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j2.mpr trivial)
  have b4 : plus l z d 4 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 4 = true ↔ (∃ i,(z i).2.val=3 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 3 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j1.mpr trivial)
  have b8 : plus l z d 8 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
  have b12 : plus l z d 12 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j3.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun a => j4.mp (eq.mp a))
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
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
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
  have b69 : plus l z d 69 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b72 : plus l z d 72 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
  have b73 : plus l z d 73 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 73 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 8 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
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
    exact eq.mpr (j5.mpr trivial)
  have b79 : plus l z d 79 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
  have b86 : plus l z d 86 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 1) (portPin (p:=z) (d:=d) (t:=l) hp 21 1 ins (by decide))
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b90 : plus l z d 90 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 1) (portPin (p:=z) (d:=d) (t:=l) hp 25 1 ins (by decide))
  have b94 : plus l z d 94 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 94 = true ↔ (∃ i,(z i).2.val=29 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 29 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b3 b4 b8 b12 b13 b20 b22 b26 b32 b49 b51 b61 b65 b69 b72 b73 b77 b78 b79 b86 b87 b90 b94 b113 b125
