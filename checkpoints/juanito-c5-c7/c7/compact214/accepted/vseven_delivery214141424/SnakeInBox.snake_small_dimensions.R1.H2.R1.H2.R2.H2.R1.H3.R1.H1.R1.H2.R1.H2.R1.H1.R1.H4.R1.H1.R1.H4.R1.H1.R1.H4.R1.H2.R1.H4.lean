import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 131404458746027)) (leaf 58384725)) (.fork (.fork (leaf 4522421) (leaf 1242968575382764907675556429942)) (leaf 35738356228129))) (.fork (.fork (.fork (leaf 4407707) (leaf 653673446877058986333161201670)) (leaf 448073278175)) (.fork (leaf 55597677) (leaf 97318390292525)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 138005018534011)) (leaf 49796268086)) (.fork (leaf 53975463) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4456849) (leaf 1020129090227928585098253926428)) (leaf 467805692693)) (.fork (leaf 56875785) (leaf 113809185431687))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel))⟩,(endC h 41 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 136904835899561)) (leaf 42951385169)) (.fork (leaf 5218380) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4424105) (leaf 911196409186092210184163819568)) (leaf 461496689413)) (.fork (leaf 56171187) (leaf 102814740209691)))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 140204578857083)) (leaf 435857973953)) (.fork (leaf 54843921) (leaf 86322065858587))) (.fork (.fork (.fork (leaf 4473317) (leaf 1084509830362490931463398277174)) (leaf 476933612333)) (.fork (leaf 57629541) (leaf 124806583574659))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 133605898084451)) (leaf 39058595863)) (.fork (leaf 4555259) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 4407775) (leaf 822024830477183337389646970892)) (leaf 452771472107)) (.fork (leaf 55941783) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 139105067032699)) (leaf 52883652708)) (.fork (leaf 54483429) (leaf 80823433846787))) (.fork (.fork (.fork (leaf 4456961) (leaf 1064685864255900868649226977326)) (leaf 473577759523)) (.fork (leaf 57236277) (leaf 120407060602907))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 18 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 138003407855771)) (leaf 46574649350)) (.fork (leaf 53582199) (leaf 66524816023605))) (.fork (.fork (.fork (leaf 4440477) (leaf 990414902064831194602836918288)) (leaf 464718308107)) (.fork (leaf 56498907) (leaf 107211444477955)))) (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 141303956300009)) (leaf 443375084243)) (.fork (leaf 55220799) (leaf 95115071037483))) (.fork (.fork (.fork (leaf 4489729) (leaf 1138976170883411369896697168012)) (leaf 35736342749201)) (.fork (leaf 58186665) (leaf 125909316690019))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 132505178595533)) (leaf 58399683)) (.fork (.fork (leaf 4538779) (leaf 1267728283084202655529647472768)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 4407735) (leaf 742796666782183246296282071052)) (leaf 451160662759)) (.fork (leaf 55777923) (leaf 99509627953203)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 139100905971885)) (leaf 51809779796)) (.fork (leaf 54303183) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4456887) (leaf 1049843277800734667185862017064)) (leaf 470893077275)) (.fork (leaf 57056031) (leaf 119307817394327))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 138001260044443)) (leaf 44562194537)) (.fork (leaf 53188935) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4424177) (leaf 945862961526514563876414799934)) (leaf 463107498759)) (.fork (leaf 56335047) (leaf 103915996946589)))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 141303956185305)) (leaf 437603017411)) (.fork (leaf 55024167) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 4489629) (leaf 1104319288916514748262704726078)) (leaf 11545476112387)) (.fork (leaf 57842559) (leaf 125906229502117))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 136903761928345)) (leaf 42280214599)) (.fork (leaf 5014110) (leaf 53332690001951))) (.fork (.fork (.fork (leaf 4407803) (leaf 871577492225609516479219892256)) (leaf 455858856691)) (.fork (leaf 56007327) (leaf 100617059360903)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 140204577906811)) (leaf 54225993848)) (.fork (leaf 54663675) (leaf 85221748859011))) (.fork (.fork (.fork (leaf 4473257) (leaf 1074605100974805312646807699506)) (leaf 475188568873)) (.fork (leaf 57432909) (leaf 124802288115811))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 138004481728683)) (leaf 48051224604)) (.fork (leaf 53778831) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4440547) (leaf 1010214688548219814063071363096)) (leaf 466194883345)) (.fork (leaf 56679153) (leaf 112706183635021)))) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 141304224768245)) (leaf 444985893593)) (.fork (leaf 55417431) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4506083) (leaf 1198399711211152762293703704676)) (leaf 35737953558581)) (.fork (leaf 58384671) (leaf 129207851573347))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨(endC h 14 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 132503030849709)) (leaf 58384765)) (.fork (.fork (leaf 4530727) (leaf 1252872095844639916863203786938)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4407727) (leaf 708149458509379421723259224078)) (leaf 450892194535)) (.fork (leaf 55630449) (leaf 98416693764227)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 138005152948451)) (leaf 50601672770)) (.fork (leaf 54139323) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4456865) (leaf 1049828770395719859609753681960)) (leaf 470624609051)) (.fork (leaf 56908557) (leaf 117110136316053))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,(endC h 61 true (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 136905641205941)) (leaf 43488321625)) (.fork (leaf 53002939) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4424117) (leaf 935920755438411884356153589818)) (leaf 461765157637)) (.fork (leaf 56302275) (leaf 102814874558491)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 141303419314385)) (leaf 437334549187)) (.fork (leaf 54876693) (leaf 88521223381137))) (.fork (.fork (.fork (leaf 4489617) (leaf 1084509830362490931464203714614)) (leaf 478410187567)) (.fork (leaf 57662313) (leaf 124807926014083))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 20 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 133606435217507)) (leaf 41743278143)) (.fork (leaf 4972590) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4407791) (leaf 841863304062557165278745624596)) (leaf 455590388467)) (.fork (leaf 55974555) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 139105067229307)) (leaf 53689057392)) (.fork (leaf 54516201) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4473219) (leaf 1064700371882249584611597336622)) (leaf 473846227747)) (.fork (leaf 57269049) (leaf 124801482793059))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 138004481400955)) (leaf 47245819920)) (.fork (leaf 53746059) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4440501) (leaf 990414902064898750246649135120)) (leaf 465926415121)) (.fork (leaf 56531679) (leaf 107212249784323)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 141304224751857)) (leaf 443643552467)) (.fork (leaf 55253571) (leaf 95119231787051))) (.fork (.fork (.fork (leaf 4506025) (leaf 1183547452611514839356069363806)) (leaf 35737416622125)) (.fork (leaf 58219437) (leaf 128108474212521))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 23 47 6 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 132507057627309)) (leaf 38521659407)) (.fork (.fork (leaf 4555177) (leaf 1267728283084220674326203465856)) (leaf 53331750395921))) (.fork (.fork (.fork (leaf 4407751) (leaf 792339658304644129070137081888)) (leaf 452503003883)) (.fork (leaf 55810695) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 139105066262651)) (leaf 52212482138)) (.fork (leaf 54335955) (leaf 76425118900227))) (.fork (.fork (.fork (leaf 4456903) (leaf 1054795642494563965795006758954)) (leaf 472235418401)) (.fork (leaf 57088803) (leaf 120406926254107))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 138001394393243)) (leaf 45099130993)) (.fork (leaf 53385567) (leaf 65427854876711))) (.fork (.fork (.fork (leaf 4432411) (leaf 965653078595662189055595044870)) (leaf 464449839883)) (.fork (leaf 56367819) (leaf 105015105904783)))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 141303956283625)) (leaf 440556167885)) (.fork (leaf 55056939) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 4489713) (leaf 1129071441495703231432567619656)) (leaf 25840603766799)) (.fork (leaf 58022805) (leaf 125908377247941))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 136903762043033)) (leaf 42686259806)) (.fork (leaf 5021748) (leaf 61029942616163))) (.fork (.fork (.fork (leaf 4424089) (leaf 911196409186092209084383756336)) (leaf 457201197817)) (.fork (leaf 56138415) (leaf 100617327796375)))) (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 140204578660475)) (leaf 54628696190)) (.fork (leaf 54696447) (leaf 85222285795459))) (.fork (.fork (.fork (leaf 4473269) (leaf 1084492905179650891422031331382)) (leaf 475457037097)) (.fork (leaf 57465681) (leaf 124805778268291))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 138004750229731)) (leaf 48856629288)) (.fork (leaf 53942691) (leaf 69823350956063))) (.fork (.fork (.fork (leaf 4440571) (leaf 1010224360840251973481186525208)) (leaf 467537224469)) (.fork (leaf 56711925) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 141304358985919)) (leaf 445254361817)) (.fork (leaf 55450203) (leaf 97318390046765))) (.fork (.fork (.fork (leaf 4522393) (leaf 1223161534422098876556561989742)) (leaf 35738356146207)) (.fork (leaf 58384687) (leaf 130307497500845))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,⟨(endC h 22 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 132503030833321)) (leaf 58384753)) (.fork (.fork (leaf 4522489) (leaf 1247918824308831417896466317432)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4407723) (leaf 673482905652448238364382052364)) (leaf 448207512287)) (.fork (leaf 55614063) (leaf 97318524526761)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 138005018599603)) (leaf 50064736314)) (.fork (leaf 54122937) (leaf 69826572574823))) (.fork (.fork (.fork (leaf 4456857) (leaf 1030033819615609698666218127392)) (leaf 470490374939)) (.fork (leaf 56892171) (leaf 114912724033613))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,(endC h 55 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 11 22 6 (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 136904835899593)) (leaf 43219853397)) (.fork (leaf 52822711) (leaf 62128917192777))) (.fork (.fork (.fork (leaf 4424109) (leaf 911196409186092210184164016176)) (leaf 461630923525)) (.fork (leaf 56187573) (leaf 102814740275227)))) (.fork (.fork (.fork (.fork (leaf 4292989) (leaf 140204713140347)) (leaf 435992208065)) (.fork (leaf 54860307) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4473321) (leaf 1084509830362490931464203583542)) (leaf 478275953455)) (.fork (leaf 57645927) (leaf 124807791796355))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 3 7 3 (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 133606032564323)) (leaf 39729766433)) (.fork (leaf 4563499) (leaf 53332287348821))) (.fork (.fork (.fork (leaf 4407779) (leaf 836910939368709853920291733522)) (leaf 455456154355)) (.fork (leaf 55958169) (leaf 99517816021045)))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 139105067163771)) (leaf 53286355050)) (.fork (leaf 54499815) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4465183) (leaf 1064700371365736244199323451438)) (leaf 473711993635)) (.fork (leaf 57252663) (leaf 120409073868827))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 138003542139035)) (leaf 46843117578)) (.fork (leaf 53598585) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4440493) (leaf 990414902064898750246514917392)) (leaf 464852542219)) (.fork (leaf 56515293) (leaf 107211712913411)))) (.fork (.fork (.fork (.fork (leaf 4325757) (leaf 141303956300021)) (leaf 443509318355)) (.fork (leaf 55237185) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 4497955) (leaf 1143928535577249675705230409806)) (leaf 35737416605713)) (.fork (leaf 58203051) (leaf 127008827564131))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 132506789388457)) (leaf 38118957065)) (.fork (.fork (leaf 4538825) (leaf 1267728283084220669928156954752)) (leaf 53330676293663))) (.fork (.fork (.fork (leaf 4407743) (leaf 747749031476021552104815771662)) (leaf 452368769771)) (.fork (leaf 55794309) (leaf 99509896421429)))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 139104127393965)) (leaf 51944013910)) (.fork (leaf 54319569) (leaf 72022507954179))) (.fork (.fork (.fork (leaf 4456895) (leaf 1049843277800734667185996234792)) (leaf 472101184289)) (.fork (leaf 57072417) (leaf 119311441666201))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 138001260109979)) (leaf 44964896879)) (.fork (leaf 53205321) (leaf 62129856913511))) (.fork (.fork (.fork (leaf 4424193) (leaf 955748349207967563039883952259)) (leaf 464315605771)) (.fork (leaf 56351433) (leaf 105015105904687)))) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 141303956250857)) (leaf 440421933773)) (.fork (leaf 55040553) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4489645) (leaf 1124119076801887445821395845190)) (leaf 18144022454287)) (.fork (leaf 58006419) (leaf 125907840344261))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [51, 52, 55, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(incC true 22 44 5 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 136903762026649)) (leaf 42548682827)) (.fork (leaf 5014111) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4424081) (leaf 871577492225609516479488327712)) (leaf 457066963705)) (.fork (leaf 56122029) (leaf 100617059377319)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 140204578398331)) (leaf 54494462076)) (.fork (leaf 54680061) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4473267) (leaf 1079557465668652625655670014100)) (leaf 475322802985)) (.fork (leaf 57449295) (leaf 124805644050563))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 19 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 138004616012003)) (leaf 48453926946)) (.fork (leaf 53926305) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4440549) (leaf 1010224360840220446634527490072)) (leaf 466329117457)) (.fork (leaf 56695539) (leaf 112711552868493)))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 141304358969585)) (leaf 445120127705)) (.fork (leaf 55433817) (leaf 97318389293101))) (.fork (.fork (.fork (leaf 4506085) (leaf 1208304440598833875863278780520)) (leaf 35738221977645)) (.fork (leaf 58384685) (leaf 129207986053219))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 132505178579089)) (leaf 58384767)) (.fork (.fork (leaf 4538755) (leaf 1267728283010415679234809266304)) (leaf 52229017165851))) (.fork (.fork (.fork (leaf 4407731) (leaf 737863646672391243276268879882)) (leaf 451026428647)) (.fork (leaf 55761537) (leaf 99509627953189)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 138005287166179)) (leaf 51004375112)) (.fork (leaf 54155709) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4456873) (leaf 1049843277800703140339202981928)) (leaf 470758843163)) (.fork (leaf 56924943) (leaf 118209782161559))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,(endC h 62 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 17 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 137997233135739)) (leaf 43756789853)) (.fork (leaf 53008689) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4424165) (leaf 940910596906454227163330347068)) (leaf 462973264647)) (.fork (leaf 56318661) (leaf 103915728511021)))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 141303419363537)) (leaf 437468783299)) (.fork (leaf 54893079) (leaf 89619258433539))) (.fork (.fork (.fork (leaf 4489627) (leaf 1104319288916514748262167855166)) (leaf 7147429601283)) (.fork (leaf 57826173) (leaf 124808194449539))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 134705544077493)) (leaf 41877512257)) (.fork (leaf 4972718) (leaf 53332689936415))) (.fork (.fork (.fork (leaf 4407799) (leaf 841863304062557166928214392852)) (leaf 455724622579)) (.fork (leaf 55990941) (leaf 100616656707719)))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 140204444672183)) (leaf 53823291506)) (.fork (leaf 54532587) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4473241) (leaf 1064700371882249584611865968686)) (leaf 473980461859)) (.fork (leaf 57285435) (leaf 124801751244899))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 138004481663099)) (leaf 47380054034)) (.fork (leaf 53762445) (leaf 68725987057749))) (.fork (.fork (.fork (leaf 4440525) (leaf 990414902064898750246649167888)) (leaf 466060649233)) (.fork (leaf 56548065) (leaf 107213323526147)))) (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 141304224768221)) (leaf 443777786579)) (.fork (leaf 55401045) (leaf 96216999387271))) (.fork (.fork (.fork (leaf 4506057) (leaf 1193447346517305449837751713954)) (leaf 35737953542185)) (.fork (leaf 58383297) (leaf 129207851311203))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 133605897822307)) (leaf 38655893521)) (.fork (.fork (leaf 4555235) (leaf 2832537685053138941085243776625896084418019386)) (leaf 53331750395977))) (.fork (.fork (.fork (leaf 4407759) (leaf 817101480593356630685620125706)) (leaf 452637237995)) (.fork (leaf 55827081) (leaf 99516339658901)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 139105066770555)) (leaf 52615184480)) (.fork (leaf 54352341) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4456905) (leaf 1059748007188411278803332268172)) (leaf 472369652513)) (.fork (leaf 57105189) (leaf 120406926319643))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 138001528610971)) (leaf 45501833335)) (.fork (leaf 53565813) (leaf 65427989127267))) (.fork (.fork (.fork (leaf 4440475) (leaf 990405230067978467210733617168)) (leaf 464584073995)) (.fork (leaf 56482521) (leaf 105015642808487)))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 141303956299993)) (leaf 440690401997)) (.fork (leaf 55073325) (leaf 94018647187587))) (.fork (.fork (.fork (leaf 4489723) (leaf 1129071441495734758279226654792)) (leaf 34636831121435)) (.fork (leaf 58039191) (leaf 125909316427875))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 21 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 136904835670185)) (leaf 42817151055)) (.fork (leaf 5021876) (leaf 62126769446957))) (.fork (.fork (.fork (leaf 4424093) (leaf 911196409186092210183895384112)) (leaf 457335431929)) (.fork (leaf 56154801) (leaf 101716972740661)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 140204578791547)) (leaf 434381398715)) (.fork (leaf 54712833) (leaf 86322065793051))) (.fork (.fork (.fork (leaf 4473315) (leaf 1084509830141125496230477217846)) (leaf 476799378221)) (.fork (leaf 57613155) (leaf 124806046703747))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 138005018271867)) (leaf 49259331630)) (.fork (leaf 53959077) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4456839) (leaf 1015176725534081272640691126410)) (leaf 467671458581)) (.fork (leaf 56728311) (leaf 112713566560333)))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 141304358985975)) (leaf 447939044063)) (.fork (leaf 55581291) (leaf 97318390276241))) (.fork (.fork (.fork (leaf 4522419) (leaf 1228109365533442170262822191216)) (leaf 35738356211743)) (.fork (leaf 58384705) (leaf 131404458745999))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,(incC true 11 22 4 (by decide +kernel))⟩,⟨(monoC true 16 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel))⟩,⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 131404458746027)) (leaf 58384725)) (.fork (.fork (leaf 4522421) (leaf 1242968575382764907675556429942)) (leaf 35738356228129))) (.fork (.fork (.fork (leaf 4407707) (leaf 653673446877058986333161201670)) (leaf 448073278175)) (.fork (leaf 55597677) (leaf 97318390292525)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 138005018534011)) (leaf 49796268086)) (.fork (leaf 53975463) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4456849) (leaf 1020129090227928585098253926428)) (leaf 467805692693)) (.fork (leaf 56875785) (leaf 113809185431687))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 136904835899561)) (leaf 42951385169)) (.fork (leaf 5218380) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4424105) (leaf 911196409186092210184163819568)) (leaf 461496689413)) (.fork (leaf 56171187) (leaf 102814740209691)))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 140204578857083)) (leaf 435857973953)) (.fork (leaf 54843921) (leaf 86322065858587))) (.fork (.fork (.fork (leaf 4473317) (leaf 1084509830362490931463398277174)) (leaf 476933612333)) (.fork (leaf 57629541) (leaf 124806583574659)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 133605898084451)) (leaf 39058595863)) (.fork (leaf 4555259) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 4407775) (leaf 822024830477183337389646970892)) (leaf 452771472107)) (.fork (leaf 55941783) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 139105067032699)) (leaf 52883652708)) (.fork (leaf 54483429) (leaf 80823433846787))) (.fork (.fork (.fork (leaf 4456961) (leaf 1064685864255900868649226977326)) (leaf 473577759523)) (.fork (leaf 57236277) (leaf 120407060602907))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 138003407855771)) (leaf 46574649350)) (.fork (leaf 53582199) (leaf 66524816023605))) (.fork (.fork (.fork (leaf 4440477) (leaf 990414902064831194602836918288)) (leaf 464718308107)) (.fork (leaf 56498907) (leaf 107211444477955)))) (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 141303956300009)) (leaf 443375084243)) (.fork (leaf 55220799) (leaf 95115071037483))) (.fork (.fork (.fork (leaf 4489729) (leaf 1138976170883411369896697168012)) (leaf 35736342749201)) (.fork (leaf 58186665) (leaf 125909316690019))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 132505178595533)) (leaf 58399683)) (.fork (.fork (leaf 4538779) (leaf 1267728283084202655529647472768)) (leaf 52231030431771))) (.fork (.fork (.fork (leaf 4407735) (leaf 742796666782183246296282071052)) (leaf 451160662759)) (.fork (leaf 55777923) (leaf 99509627953203)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 139100905971885)) (leaf 51809779796)) (.fork (leaf 54303183) (leaf 72020360470531))) (.fork (.fork (.fork (leaf 4456887) (leaf 1049843277800734667185862017064)) (leaf 470893077275)) (.fork (leaf 57056031) (leaf 119307817394327))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 138001260044443)) (leaf 44562194537)) (.fork (leaf 53188935) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4424177) (leaf 945862961526514563876414799934)) (leaf 463107498759)) (.fork (leaf 56335047) (leaf 103915996946589)))) (.fork (.fork (.fork (.fork (leaf 4309291) (leaf 141303956185305)) (leaf 437603017411)) (.fork (leaf 55024167) (leaf 89619526868995))) (.fork (.fork (.fork (leaf 4489629) (leaf 1104319288916514748262704726078)) (leaf 11545476112387)) (.fork (leaf 57842559) (leaf 125906229502117)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 136903761928345)) (leaf 42280214599)) (.fork (leaf 5014110) (leaf 53332690001951))) (.fork (.fork (.fork (leaf 4407803) (leaf 871577492225609516479219892256)) (leaf 455858856691)) (.fork (leaf 56007327) (leaf 100617059360903)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 140204577906811)) (leaf 54225993848)) (.fork (leaf 54663675) (leaf 85221748859011))) (.fork (.fork (.fork (leaf 4473257) (leaf 1074605100974805312646807699506)) (leaf 475188568873)) (.fork (leaf 57432909) (leaf 124802288115811))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 138004481728683)) (leaf 48051224604)) (.fork (leaf 53778831) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4440547) (leaf 1010214688548219814063071363096)) (leaf 466194883345)) (.fork (leaf 56679153) (leaf 112706183635021)))) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 141304224768245)) (leaf 444985893593)) (.fork (leaf 55417431) (leaf 96218610196615))) (.fork (.fork (.fork (leaf 4506083) (leaf 1198399711211152762293703704676)) (leaf 35737953558581)) (.fork (leaf 58384671) (leaf 129207851573347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 132503030849709)) (leaf 58384765)) (.fork (.fork (leaf 4530727) (leaf 1252872095844639916863203786938)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4407727) (leaf 708149458509379421723259224078)) (leaf 450892194535)) (.fork (leaf 55630449) (leaf 98416693764227)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 138005152948451)) (leaf 50601672770)) (.fork (leaf 54139323) (leaf 72018749857795))) (.fork (.fork (.fork (leaf 4456865) (leaf 1049828770395719859609753681960)) (leaf 470624609051)) (.fork (leaf 56908557) (leaf 117110136316053))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 136905641205941)) (leaf 43488321625)) (.fork (leaf 53002939) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4424117) (leaf 935920755438411884356153589818)) (leaf 461765157637)) (.fork (leaf 56302275) (leaf 102814874558491)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 141303419314385)) (leaf 437334549187)) (.fork (leaf 54876693) (leaf 88521223381137))) (.fork (.fork (.fork (leaf 4489617) (leaf 1084509830362490931464203714614)) (leaf 478410187567)) (.fork (leaf 57662313) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 133606435217507)) (leaf 41743278143)) (.fork (leaf 4972590) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4407791) (leaf 841863304062557165278745624596)) (leaf 455590388467)) (.fork (leaf 55974555) (leaf 100615582834823)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 139105067229307)) (leaf 53689057392)) (.fork (leaf 54516201) (leaf 85218258313243))) (.fork (.fork (.fork (leaf 4473219) (leaf 1064700371882249584611597336622)) (leaf 473846227747)) (.fork (leaf 57269049) (leaf 124801482793059))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 138004481400955)) (leaf 47245819920)) (.fork (leaf 53746059) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4440501) (leaf 990414902064898750246649135120)) (leaf 465926415121)) (.fork (leaf 56531679) (leaf 107212249784323)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 141304224751857)) (leaf 443643552467)) (.fork (leaf 55253571) (leaf 95119231787051))) (.fork (.fork (.fork (leaf 4506025) (leaf 1183547452611514839356069363806)) (leaf 35737416622125)) (.fork (leaf 58219437) (leaf 128108474212521))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 132507057627309)) (leaf 38521659407)) (.fork (.fork (leaf 4555177) (leaf 1267728283084220674326203465856)) (leaf 53331750395921))) (.fork (.fork (.fork (leaf 4407751) (leaf 792339658304644129070137081888)) (leaf 452503003883)) (.fork (leaf 55810695) (leaf 99513654517813)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 139105066262651)) (leaf 52212482138)) (.fork (leaf 54335955) (leaf 76425118900227))) (.fork (.fork (.fork (leaf 4456903) (leaf 1054795642494563965795006758954)) (leaf 472235418401)) (.fork (leaf 57088803) (leaf 120406926254107))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 138001394393243)) (leaf 45099130993)) (.fork (leaf 53385567) (leaf 65427854876711))) (.fork (.fork (.fork (leaf 4432411) (leaf 965653078595662189055595044870)) (leaf 464449839883)) (.fork (leaf 56367819) (leaf 105015105904783)))) (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 141303956283625)) (leaf 440556167885)) (.fork (leaf 55056939) (leaf 91819355463811))) (.fork (.fork (.fork (leaf 4489713) (leaf 1129071441495703231432567619656)) (leaf 25840603766799)) (.fork (leaf 58022805) (leaf 125908377247941)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 136903762043033)) (leaf 42686259806)) (.fork (leaf 5021748) (leaf 61029942616163))) (.fork (.fork (.fork (leaf 4424089) (leaf 911196409186092209084383756336)) (leaf 457201197817)) (.fork (leaf 56138415) (leaf 100617327796375)))) (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 140204578660475)) (leaf 54628696190)) (.fork (leaf 54696447) (leaf 85222285795459))) (.fork (.fork (.fork (leaf 4473269) (leaf 1084492905179650891422031331382)) (leaf 475457037097)) (.fork (leaf 57465681) (leaf 124805778268291))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 138004750229731)) (leaf 48856629288)) (.fork (leaf 53942691) (leaf 69823350956063))) (.fork (.fork (.fork (leaf 4440571) (leaf 1010224360840251973481186525208)) (leaf 467537224469)) (.fork (leaf 56711925) (leaf 112711552966797)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 141304358985919)) (leaf 445254361817)) (.fork (leaf 55450203) (leaf 97318390046765))) (.fork (.fork (.fork (leaf 4522393) (leaf 1223161534422098876556561989742)) (leaf 35738356146207)) (.fork (leaf 58384687) (leaf 130307497500845))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 132503030833321)) (leaf 58384753)) (.fork (.fork (leaf 4522489) (leaf 1247918824308831417896466317432)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4407723) (leaf 673482905652448238364382052364)) (leaf 448207512287)) (.fork (leaf 55614063) (leaf 97318524526761)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 138005018599603)) (leaf 50064736314)) (.fork (leaf 54122937) (leaf 69826572574823))) (.fork (.fork (.fork (leaf 4456857) (leaf 1030033819615609698666218127392)) (leaf 470490374939)) (.fork (leaf 56892171) (leaf 114912724033613))))) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 136904835899593)) (leaf 43219853397)) (.fork (leaf 52822711) (leaf 62128917192777))) (.fork (.fork (.fork (leaf 4424109) (leaf 911196409186092210184164016176)) (leaf 461630923525)) (.fork (leaf 56187573) (leaf 102814740275227)))) (.fork (.fork (.fork (.fork (leaf 4292989) (leaf 140204713140347)) (leaf 435992208065)) (.fork (leaf 54860307) (leaf 87421576536091))) (.fork (.fork (.fork (leaf 4473321) (leaf 1084509830362490931464203583542)) (leaf 478275953455)) (.fork (leaf 57645927) (leaf 124807791796355)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 133606032564323)) (leaf 39729766433)) (.fork (leaf 4563499) (leaf 53332287348821))) (.fork (.fork (.fork (leaf 4407779) (leaf 836910939368709853920291733522)) (leaf 455456154355)) (.fork (leaf 55958169) (leaf 99517816021045)))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 139105067163771)) (leaf 53286355050)) (.fork (leaf 54499815) (leaf 85214231765019))) (.fork (.fork (.fork (leaf 4465183) (leaf 1064700371365736244199323451438)) (leaf 473711993635)) (.fork (leaf 57252663) (leaf 120409073868827))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 138003542139035)) (leaf 46843117578)) (.fork (leaf 53598585) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4440493) (leaf 990414902064898750246514917392)) (leaf 464852542219)) (.fork (leaf 56515293) (leaf 107211712913411)))) (.fork (.fork (.fork (.fork (leaf 4325757) (leaf 141303956300021)) (leaf 443509318355)) (.fork (leaf 55237185) (leaf 95115071070253))) (.fork (.fork (.fork (leaf 4497955) (leaf 1143928535577249675705230409806)) (leaf 35737416605713)) (.fork (leaf 58203051) (leaf 127008827564131))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 132506789388457)) (leaf 38118957065)) (.fork (.fork (leaf 4538825) (leaf 1267728283084220669928156954752)) (leaf 53330676293663))) (.fork (.fork (.fork (leaf 4407743) (leaf 747749031476021552104815771662)) (leaf 452368769771)) (.fork (leaf 55794309) (leaf 99509896421429)))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 139104127393965)) (leaf 51944013910)) (.fork (leaf 54319569) (leaf 72022507954179))) (.fork (.fork (.fork (leaf 4456895) (leaf 1049843277800734667185996234792)) (leaf 472101184289)) (.fork (leaf 57072417) (leaf 119311441666201))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 138001260109979)) (leaf 44964896879)) (.fork (leaf 53205321) (leaf 62129856913511))) (.fork (.fork (.fork (leaf 4424193) (leaf 955748349207967563039883952259)) (leaf 464315605771)) (.fork (leaf 56351433) (leaf 105015105904687)))) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 141303956250857)) (leaf 440421933773)) (.fork (leaf 55040553) (leaf 89620063739907))) (.fork (.fork (.fork (leaf 4489645) (leaf 1124119076801887445821395845190)) (leaf 18144022454287)) (.fork (leaf 58006419) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 136903762026649)) (leaf 42548682827)) (.fork (leaf 5014111) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4424081) (leaf 871577492225609516479488327712)) (leaf 457066963705)) (.fork (leaf 56122029) (leaf 100617059377319)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 140204578398331)) (leaf 54494462076)) (.fork (leaf 54680061) (leaf 85222151577731))) (.fork (.fork (.fork (leaf 4473267) (leaf 1079557465668652625655670014100)) (leaf 475322802985)) (.fork (leaf 57449295) (leaf 124805644050563))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 138004616012003)) (leaf 48453926946)) (.fork (leaf 53926305) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4440549) (leaf 1010224360840220446634527490072)) (leaf 466329117457)) (.fork (leaf 56695539) (leaf 112711552868493)))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 141304358969585)) (leaf 445120127705)) (.fork (leaf 55433817) (leaf 97318389293101))) (.fork (.fork (.fork (leaf 4506085) (leaf 1208304440598833875863278780520)) (leaf 35738221977645)) (.fork (leaf 58384685) (leaf 129207986053219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 132505178579089)) (leaf 58384767)) (.fork (.fork (leaf 4538755) (leaf 1267728283010415679234809266304)) (leaf 52229017165851))) (.fork (.fork (.fork (leaf 4407731) (leaf 737863646672391243276268879882)) (leaf 451026428647)) (.fork (leaf 55761537) (leaf 99509627953189)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 138005287166179)) (leaf 51004375112)) (.fork (leaf 54155709) (leaf 72019286728707))) (.fork (.fork (.fork (leaf 4456873) (leaf 1049843277800703140339202981928)) (leaf 470758843163)) (.fork (leaf 56924943) (leaf 118209782161559))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 137997233135739)) (leaf 43756789853)) (.fork (leaf 53008689) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4424165) (leaf 940910596906454227163330347068)) (leaf 462973264647)) (.fork (leaf 56318661) (leaf 103915728511021)))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 141303419363537)) (leaf 437468783299)) (.fork (leaf 54893079) (leaf 89619258433539))) (.fork (.fork (.fork (leaf 4489627) (leaf 1104319288916514748262167855166)) (leaf 7147429601283)) (.fork (leaf 57826173) (leaf 124808194449539)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 134705544077493)) (leaf 41877512257)) (.fork (leaf 4972718) (leaf 53332689936415))) (.fork (.fork (.fork (leaf 4407799) (leaf 841863304062557166928214392852)) (leaf 455724622579)) (.fork (leaf 55990941) (leaf 100616656707719)))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 140204444672183)) (leaf 53823291506)) (.fork (leaf 54532587) (leaf 85221614641283))) (.fork (.fork (.fork (leaf 4473241) (leaf 1064700371882249584611865968686)) (leaf 473980461859)) (.fork (leaf 57285435) (leaf 124801751244899))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 138004481663099)) (leaf 47380054034)) (.fork (leaf 53762445) (leaf 68725987057749))) (.fork (.fork (.fork (leaf 4440525) (leaf 990414902064898750246649167888)) (leaf 466060649233)) (.fork (leaf 56548065) (leaf 107213323526147)))) (.fork (.fork (.fork (.fork (leaf 4342113) (leaf 141304224768221)) (leaf 443777786579)) (.fork (leaf 55401045) (leaf 96216999387271))) (.fork (.fork (.fork (leaf 4506057) (leaf 1193447346517305449837751713954)) (leaf 35737953542185)) (.fork (leaf 58383297) (leaf 129207851311203))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 133605897822307)) (leaf 38655893521)) (.fork (.fork (leaf 4555235) (leaf 2832537685053138941085243776625896084418019386)) (leaf 53331750395977))) (.fork (.fork (.fork (leaf 4407759) (leaf 817101480593356630685620125706)) (leaf 452637237995)) (.fork (leaf 55827081) (leaf 99516339658901)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 139105066770555)) (leaf 52615184480)) (.fork (leaf 54352341) (leaf 80823165411331))) (.fork (.fork (.fork (leaf 4456905) (leaf 1059748007188411278803332268172)) (leaf 472369652513)) (.fork (leaf 57105189) (leaf 120406926319643))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 138001528610971)) (leaf 45501833335)) (.fork (leaf 53565813) (leaf 65427989127267))) (.fork (.fork (.fork (leaf 4440475) (leaf 990405230067978467210733617168)) (leaf 464584073995)) (.fork (leaf 56482521) (leaf 105015642808487)))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 141303956299993)) (leaf 440690401997)) (.fork (leaf 55073325) (leaf 94018647187587))) (.fork (.fork (.fork (leaf 4489723) (leaf 1129071441495734758279226654792)) (leaf 34636831121435)) (.fork (leaf 58039191) (leaf 125909316427875)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 136904835670185)) (leaf 42817151055)) (.fork (leaf 5021876) (leaf 62126769446957))) (.fork (.fork (.fork (leaf 4424093) (leaf 911196409186092210183895384112)) (leaf 457335431929)) (.fork (leaf 56154801) (leaf 101716972740661)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 140204578791547)) (leaf 434381398715)) (.fork (leaf 54712833) (leaf 86322065793051))) (.fork (.fork (.fork (leaf 4473315) (leaf 1084509830141125496230477217846)) (leaf 476799378221)) (.fork (leaf 57613155) (leaf 124806046703747))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 138005018271867)) (leaf 49259331630)) (.fork (leaf 53959077) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4456839) (leaf 1015176725534081272640691126410)) (leaf 467671458581)) (.fork (leaf 56728311) (leaf 112713566560333)))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 141304358985975)) (leaf 447939044063)) (.fork (leaf 55581291) (leaf 97318390276241))) (.fork (.fork (.fork (leaf 4522419) (leaf 1228109365533442170262822191216)) (leaf 35738356211743)) (.fork (leaf 58384705) (leaf 131404458745999))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x5740b2816d02e605e40c08189032606740d381b1055a070415b82bd049e074c18582c503c20b3416981eb05b60b7c12c81f705ca07fc12e833d091a0c7c1798255046a103423583bb0a461442293c003001e0d4c1aa827b02aa05740b2816d0a4e093415781b30352067c0ca818b030605ec0ba828f02de090c0b383a502be08e40ab826d04fa09d409f45278006003c1a983d107a608e4121826d052204fc0b7827502ce09f40af81568a43000c007835503760ab40d9824d03520f4c0cf8243032a0a3c0c5818302f5147e000800b00120054001800f000e004c1a5835306aa0f5c1f9802304a2085c28b812f0a32047408f82f7073e091428f845b086a0f4c1d2825309ee093411c82c7012609ac0ea80ad027a0afc05080ab04e6070c285850d055e11ac0d98511035208f40cf827b032a05540c5815d052a05940bc817302d9147e0058009002a000c0078007002600141aa83d707b20fcc011800d04a2096c01d821704120b8428c811d023e0e2c17c8331073e146c121828b02ee0a4c0c48193033a069c0d8851f04a613dc16380930172037c08781d5015a034c0798113057e028405580c901de041c0e184ab037a06d40d581a1032e063414b817b051e05b40b2815d02aa148422c845d08fe11f4252824d00860ab4157804d03820adc0d98047057a093c0d481d30616067c162819503c20b340c582d3052a0b6c0bc8259051a11ec0b5828504aa058c120831f04fe0e5424684e105fa0e6411f4521802a000c00783530046085c28b812f0a32047408f82f7073e142c286850508d60f442888239047a09ac13d82730279147e000800b00120054001800f00260014008834505ce0d4c1aa80170046094410582170a2e04bc28c811d023e0e2c17c82f7073e146c1198125087610f422f84370872093415882ad036a07040d582bd0342074c0cb81d9031a0a5c0bd828f02da05940ae8155029a09d409f851d0a3e04c413382610a4209cc09e826b04720ef41d4838f0a4e0b4c0f082cb03b6075415f81c3056e0abc12781b3061606a40cf819503160a540bc828d02d60a140b1824102b609fc0a98279047a0e442918397098a0dec201838306fe095411f823505fa0bb4190848d090601bc03a80668a4f0014008802304a2096c01d821704120b8428c811d023e0e2c17c82f7066207ac16d82df04b207dc17281ff04ba0cf4293823d04f2054c0ad828102c605ac143828d048205e414a818b032a067c0d481b3055e070c15c82bf049e075418581db091a0b341bd831f05ea0bcc12a823f046a11ac1bb8399080e134c27f8085015a02a2293c00b0022005c1058519023a047c17b839f0722148c29284c5099e13241b680b308d2034c06184ba8a4b00140088023042e146408e811f07160dec1bf848d05e208d2291c0110046085c06380d901a603cc05980f1099e100c2854521800a004400b802304a2096c01d820b042e146408e811f07160be417b839f029609ec0a9823d02b60a041c8816302d60a1c146824102f20e5c14a818b032a067c0d481b3055e070c15c82bf049e075418581db03c20b4c0f582df03ee0b940ff825d067a12341bd82f505e6131411f823501420ddc056808509a5147e001800f000a00441a980170046094412d803b0416085c28c811d023e0e2c17c82f7073e04dc136813d047209cc1de83a9029609ec0a9823d02b60e440b1816b050e0a341208179072e0a540c58195033e06a40d982af03860ae415f824f03aa0c2c0ed81e105a607ac16f81f705ca07fc12e833d091a0dec26784c50166034c063451d8002002c1a28023001a085c28c811d023e0bdc1cf851b046608c4255812300fa097c056812b014202ac133850b0a1a04c42358511026e08f409e827b04e5146e000800b00120054001800f000e004c0028011068e0d241a5835306aa0f5c1ec802304a2096c01d821704120b840f68517025e146408e811f07160be417b8331073e0d641b7835f07420f341a8836907660d3411c8243049a08dc11d8245046209ac091813d024e09cc0a5815302b6058c0b5828d02f20a540c58195033e06a40d982af03860afc0ea81db03c2146c129843d08be105412b82d305aa07ac16d81e3059a0b7c12c81dd03ee0b940eb81ff04ba0b0419e81c505720ac412781b5061606ac24681a106f60c7c17a819704aa0634235829702f60a3c0b6828702ca09040ae828102aa08fc13d823d0a220e6c05084d3015a021228dc009002a001c009800500220f6400b802304a2096c01d820b042e082417081ed03d2079428c811d023e0e2c17c82f706620e7c16382c903c60b3c0eb81e705aa0b040f582db04ae071415c82df04b21114223846108860ac412781f705ca09740da830b03fe0cf40d5848d03420dec18f82f505e6065c12a818d08d60a5c0bd828f02da0a1c0b2824102ba0a040aa823f029a09ec13a823d027e14441cd826d0142036407a8131015a03cc0828267010a0224072810304c2134c26f8503046a119c1e484b48a33046c08c45178002002c1a28347025a04ac28b823306a20d3411b823104ca048c09481268a2f00040058347024a097c094812304ca08c41a782368a2b0004005834507620ecc118823304be048a289c00700260f5c1ec83f7081e094c12b82c505a60782288c011002e082c1c884030991) (q (ReplayFast.packedGroup 6 0x6840cb818d052e05ec147816d050e0594120815d02aa09ec11e84df09c60e6c10a84e68a2b001c00983d707b2096c01d820905c207b40f481e503ba0b240f1825305aa105412b451b8002002c00480150006003c0038013000a00441a2834906960d4c1aa83d70046094412d803b042e082417081ed03d2079428b812f026a04ec28c811d023e0e2c17c82f7073e146c11981250a2a11142238461088210fc208840f082a110c1268243048a08ec12982710592075c16081c5056206d40d581a1032e063414b817b051e05b40b2815d02aa053413a813f0a4e08f413c827b02a609cc0ad8281027a058c09b826b02d60a1c0988239051a090413383bd06c205e4130851d052a0e540c58195033e06a40d982af03860ae415f824f03aa0c2c16381e3059e079c0f582df03ee0b940ff825d067a12341bd831f05ea0bcc12a823f046a0e641bb840706ca12dc26f809b015a0222293c0010016000c0078011068a0d4c1b18519023e146c11983910a5202b4040851101a602d42938239097e09b41a781310462099c091812b04bd149e0088519023a047c1cf83a9071e136a288c023042e146408e811f05ee0e7c06380d10a16143423585108a2b00040058009002a000c007800700260014008834506960d8c1eb83d9002e008c128825b0076082c10b820905c207b428c811d023e0be417b839f0a3608cc12b82d503c607740eb82c1038a14541ed83dd07be0f841fb83b706ce0dac129824504620b1c09181d504be0afc09581c304ce06f409881b5026e06ac09e81a10286065c0a4818d02a20a5c0ac817b02c205a4293845d08b611fc23e851f02d60a140b1824102b613940a98089019209e405680d3047a028405280ab015e131c26284bf074e100c1c7850708da136a293c0150006003c1a9835506c6006400e80350072094412d803b0a32047408f82f905ee0e7c293842f07a60e941268239055e09b40d9813f035205140cf814b032a054c0c5815b052a058c0bc816b02e605c40b6828702ee0594120829302ba0a040c481550326053413d819d028e08f40d381410a5206c4153826f015a0ab409980850112070415b826909ca137415e824f04c608bc10883c703a60c2c1258513063207ac16f81f705ca07e40ff820704ba0cf429284a9090a08ac1a0820d09aa08fa293c0150006003c0038013000a00441a9835507ae0f64011825104b6085c28c811d023e0e2c121828b051e05dc0b6829302ca06240ae819302aa06740a681a7028e06c40a0852704720ef41d483d1049a143c28282ad067a02640e082b7015a0af412780a30156074c185850b0a2610340f584cf05be0dec0fb81ff0919149e0028011002e008c01a803904a2096c01d820b042e08241708519023a047c1c582f905ee0cc41cf826d04de04fc099814504d2052c13d826302a608f40ad82810a52058c056816b050e0224146824102f20a540c58195033e06a40d981bb03820adc15e824f03a60c2c28982c503d60b6c16682df04b207dc17281ff040e097419e833f0a4a1234262831f05ea0bcc06c8255047e08d4079840d08d60eec20380e501da13fc258822b07fe12a411784e48a3f002400a8003001e0d5422e845b049a090c157828d036605e40d48295033e06540c545158002002c001800f068a0d241a5835306aa145c09781350276146c119823b04e205240a8815902c205a428a82450a3e0d841d183cf069e08e4121824d04620ac409181b504be06ac09581a104ce065c098818d04da0a5c09f817b04ea0a3c0a6816d02aa05940ae45158016002400a8003001e001c009800500220d541eb83d90046094412d803b042e08241708519023a047c1c582f706620f8c1f383f90a2a094c09582c704ce075409882bf026e070c09e81bd04e606d40a581ab02a606840ad819702c606340b5818502fa149c11e83910a46116422e845b094a09341218043051a01340bc8047009206040c48193033a069c0d882ad03820adc15e824f03a60c2c16281e1059a0b4c16d825908f6095418f848d05fa045410e8121064e0c9424e832b0941148e00a8003001e001400883530046094412d803b042e146408e811f071614a405680990a46090c282852b05220a3421983d1018e03640b781790472034c0798167030209b405b80f102be062409f850b02ae064c13a840d029e06740a68277034e05540a081b102ba09bc0b2813302da09a4290826303820adc15e824f03a60c2c16281e105a607ac16f81f705ca07fc12e833d091a0bcc11a83bb080e13c2291c003001e0d541e9824d055e148c0d98141035209dc0cf814f032a055c0c5815f0306059c0bd817502dd14ae00a8003001e00141a980170046094412d803b0416085c10482e10a32047408f838b05ee0cc41cf82430a0a0a4414683d102de05e411c8167030209b40af8189027e055c0c98275029e06740a68277034e05540a081b102ba09bc0b2813302da09a4290826303820adc15e824f03a60c2c16281e1059a0b4c0f582db05be09640fb82e503fe097419e8525091a132418f846b04a914a601182170a32047408f82f7073e0284055850b0a1a11ac2884523802a000c007800500220d4c011825104b600ec10b820905c2146408e811f07160bdc198839f085a0e94214823904da09bc09f813304ea09a40a6826302aa) (ReplayFast.packedGroup 3 0xd741c2836107460f3c1b583b50472090c126823b048a09ac09e82730296054c0ad816302d60a340bc8295031606540cf81a903660abc0e182bf03aa076c0f0851503ae0b040e282b1036a06ac0d08197031a0a5c0bd828f02da05940ae815504f608f41c885290a2202b40698089011602d4293844704ae0b4c16d825908e211cc23784db09760e9c07e84c9020a03d2293c0010016000c007834706920d2c1a9835506c600840118251042e145c0978519023a047c17c82f7073e146c11b835d070a0d841d183cf06d60ed411c8243049a08ec122826b027a09cc0a5815302b6058c28a81d70582071415881b50356))) (q (ReplayFast.packedGroup 2 0x8ec122826b027a09cc0a5815302b6058c0b5828d02f20a540c58195033e06a40d982af03860afc0ea851908c2117c12b825305aa078c16345198002002c00a8003001e001c009800500220d1c1a4834b06a60d541ec801704a2096c01d820b04120b8428b812f0a32047408f82f706620e7c28d823706b6) (q (ReplayFast.packedGroup 1 0x2c00480150006003c0038013068e0d241a5835306aa0f5c1ec825104b600ec10482e103da145c097851b046e0d841d183cf06d60ed411c8243049a) (ReplayFast.packedGroup 0 0x2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x21000001100002000000000000200000110000090000000020600000081000260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x21000001100002000000000000200000110000090000000020600000081000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x383d50025)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0xa0000000000000000000000000 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x146c28e8243055e0f4c12645278002002c001800f000e004c002834906960d541eb83d907f6104c1f883ef04760914129825704b600ec10482e103da0b540f182c703aa07340e28517023a047c17c82f706620e841e6834d0486093411882b1055e048c0da81c30572049c0d582a30396093c09481a103a609940cb82c5025e063414e81e104d60a5c169813d02f607ac16d8273051e0b7c12c814b02da07dc212815302ca08040ad815d0502058c0aa828704f6090411e84210a4a0bd417e851c8a4b00441fe80170416145c08e811f05ee0e7c1f48115047e08741c1839b0242132c29180c709f2034c05d45218002002c00480150006003c0038013000a00441a2834906960d541eb83d907f6104c1f883ef07fa005c011823b048a094c12b825b0076082c10b820905c207b416a81e3058e07540e681c50a2e047408f82f706620bec1cf83e9046604940948265025e09ac09e82730296054c0ad81630a4210b422d83d30852093415882af036a070c15c81ab0546072c12781a103a60c2c0cb82c5031a0a740f082cd052e0b4c0bd81eb05b605d416f825902de07dc172842502ce07fc100825d02be0cf40ab848d06f60c7c17a82f304aa0454235821d0242148c27c80bb01c2034c07980c701d61324267823d077609f411a827504c204fc133826d02611486000800b00120054001800f000e004c002801106920d2c1b183d707b20fec20983f107de005c011800d04760914129825704b600ec105821704120b840f682d503c60b1c0ea81cd038a06fc0db81ad034606640c7829902fa145c08e811f05ee0cc417d839f07d2090c148816f02ce057c0ab851b022a0874090851f03860ae40e5824f03a60c2c16281e1059a0b4c0f582db05be09640fb82e5084a07fc1008521046212ac091807d01aa097c05680f30256028405580e704ce12fc098845d04da0974285813f067a11ac13a848d04fa0dec264823c8a4300040058009002a000c007800700260014008834906960d541eb83d907f6104c1f883ef07fa005c011823b048a094c12b825b0076082c10b820905c207b416a81e3058e07540e681c5037e06dc0d681a30332145c08e811f05ee0bec1cf83e90a4205540ae828302ca08fc0b6828f02f60a5c0c6829f032e06840d582a5036a0ac4126845d04ba0cf4246837b063e0bcc12a846b0a4613e405d80d30182031c264823d04fa09d409f826d0262099c130823507760ddc20384b08a47000417483030a2e047408f838d07d60fb4123824906220c5424b45218002002c003801306920fbc11d8517023a0be417b814d04f609d411e813f084209b4098826704c214841bc8397047e0904140828902c9148600480150006003c002801106c6005c011820b042e145c08e811f05ee0bec1cf83e9098e02840568081097e117412e8519067a0bcc246451f8002002c00480150006003c003801300220d241a5835507e20fbc1fe80170046003411d82450416085c28b811d023e0be417b839f07d206f415781b5049a06ac22e81a1032e063414e829702f60a3c0b6828702ca09040ae828102aa08fc0a6827b04ea08f409f8383073609b426281310142031c06c8267015a034c079826100fa02ec07884ab0a16143428c840b084a0c1427c83eb048d146e000800b000e004c002834906960fc41f7823b048a0bd417e851d037a06d40d581a1032e063414b817b051e05b40b2815d02aa053413a813f04da04c4133812b04c2097c28d8123046114760038013000a0f5c1ec83fb0826008c129825704b600ec10b820905c207b416a81e3058e07540e68517023a0bec0e182b90396093c0e9830b058a12340f081ff05a607dc16f81ea8a3700040058009002a000c007800700260014008834b05ce0d541f880170036008c015824504b6082c10b8517023a047c17c82f706620bec1cf83e9037a0abc0da824d035611740d08197031a0a7414b817b051e05b41438165048205740aa827b047a0e5c28c82ed05e2083c182848d048e01bc0ff83eb07ea01d40fb84c700ce0b7c086848305b2044c1108259021610642774519800e004c00883f307f60ff400b8023006a00dc10582170a2e047408f82f7073e0fa411a83bb06fe131405080d9015a03cc04a80e501da03c4285822d0816101c27f84b104560ddc1e084fc8a2f046c08c45158002002c001800f000e004c0088345068e0d241a983ef002e08ec10581730a2205b411b816502ba05540a68275027e145411c83bd06be0e941198243024a0a34094816b04ca058c097815b026a054c09d814b04e209cc0a48279027a054411e813702b209fc0988161047e099c142812b04c2090412f82350736048c1b284c5046203641bb80f301ca12ba28ac001001600540078007002600441a2834907de005c11d820b04da04c4133812b0a26048c118834d04660494094826104ca08d4097826b027a09cc0a5827b02a608f40ad828106fe058c11f816b06ee0de414684c5048602842178429015a021426845138002002c001800f000e004c1a2834907de08ec093825f025208cc13283a1025e090c135828d027a05ac13981630296056c0a945118002002c001800f000e004c1a2834906a60fbc11d836107460d3c1a88239048608c4119828d0246097c0b5812b02c604b40ad812f02a609ac0a582730279) (ReplayFast.packedGroup 5 0xd4411c8243049a08c411982b1055e048c0da81c30572097c0d582a30396093c09581a103a604b40cb82c5025e063414e81e104d60a5c169813d02f607ac16d8273051e0b7c12c814b02da07dc212815302ca08040ad828102ba058c0aa828704f6090411e84210a4a0bd417e851c8a4f00040058003001e001c009800500220d141a4834b06a60d541eb83d907f6104c1f883ef04760914129825704b600ec10482e103da0b540f182c703aa07340e28517023a047c198852704720ea41c7836106be0e941e882330486093409282b1055e04a40da81c3057209940d582a30396093c09781a103a604d40cb82c50276063414e81e104e20a5c169817b03d60b6c14782df04b205b40fb842502ca08040ae81550a460bd417e851c8a47002c00380130022104c1f883ef07fa005c006820b0a2e047408f838905ee0e7c1f48115043a04842918529047a108427c80a7017603ec05680d3020a01f404380c7020212ac26384db072e1362294c0010016001c009801106920fbc1fe80170476082c28b811d023e0be41cf83e904f209ec0a9827302b60a0409e8163047e04dc14381310482099c095825f024608c41cc83950a3602b404e80a7097611a427c451b802a001c00983fb0826145c08e811f05f20e7c04480990a0a11fc23e84e08a4f00040058003001e001c009834506920d2c1aa83d707b20fec20983f107de08ec122825304ae096c01d820905c207b416a81e3058e07540e681c5037e06dc0d681a30332063c14c817d0a2e047417b8527046604940948265025e09ac09e82730296054c0ad81630a3614a4121829102de059c0af81570a5608f413d827d02aa09d40ae813f02ca09b40b68131051e099c0bd812b052e097c0c68123032e08c40d0834f035614840da83d105620932295c0010016000c007800700260d2c1aa83d707b20fec20983f1048a094c12b825b0076082417081ed05aa078c16381d5039a071428b811d023e0be4198852b069e148428f83d103860ae412681cb049e0ac40e981b5058a06ac15181e103420b4c0cb81eb05b6063414e82df04b20a5c0fb8425084205ec100828f02da0a1c0b2824105021492295c0010016000c0078007002600441a4834b06aa0f5c1ec83fb08260fc41f78017001a08ec122825304ae096c01d820b04120b840f682d503c60b1c0ea81cd038a145c08e811f05f20bdc1cf83e90462048c12f812b04ce04c4136813f04ea05340aa815d0506059411f816d05120e0c147824102f60e6c14b84c5031a02840cb80ad034201f40d584ab036a0f3c158824c8a53000c00783a3074a148228dc003001e00141aa82f505fa)) (q (ReplayFast.packedGroup 4 0xc0078007002600441a2834706920d2c1a9835507e20fbc00b823b048a082c28b811d023e0be417b839f07d2149c14a817902e614440b6823702ca05740aa814d04ea04fc12682af036606a40cf81950a3610bc22d83a1074a10ac1198239024a09b4094813104ca099c097812b04c209ac12f813d024609cc118814b04f6054c11e815b02c605ac1438171048205dc1ca83970526137428c829b01120c14056824701420fd4263451b8002002c001800f000e004c1a2834706920d2c1a983f107de08ec1228527052a05e4288823704860a340b5816302b6054c0a58273027a04dc09882670256146c119835f069a08e411885130245146e000800b0006003c003801300220d1c1a4834b06a60fc41f78017004608ec122820b042e145c08e811f05f20bdc1cf83e90a4e0a540bc8511046e049412f812902460994118812f026a09ac09d823904e20e3c0a4827902a208f40ac8161050a09041ca83970a3602b404e80a1015612ec26384690816141a293c0010016000c0078007002600141a2834706920d2c1a9835507ae0f641fd841307e20fbc11d824504a6095c12d803b04120b840f682d503c60b1c0ea81cd038a145c08e811f05f20bdc198818b032a067c0d481b3037607040e481d10586077c1688527046e0d841d183cf069e) (q (ReplayFast.packedGroup 2 0x146c28c845b0386072c0e982c503c20b4c0f582df05ca097419e851d06f60bd417985148a2300040058003001e001c0098345068e0d241a5835307e20fbc11d82450a4e0a540bc8511046e0f341e883d3046608e41218125051a04a40b5826502c604bc0ad826b02a604f40a582728a3300040058009002a) (ReplayFast.packedGroup 1 0x10016002400a800700260014008834b07ae0f641fd841307e20914129825704b600ec28b811d023e0be417b839f07d2149c14a81790a22))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x21000002100002000000000000200000110000090000000020600000081000260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x21000002100002000000000000200000110000090000000020600000081000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x383d50025)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0xa0000000000000000000000000 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x9540f682d5059914e600280110a32047408f838b070e071415d81cd049e07541858537058e0dd416785110676095229bc0010016001c0098005068a0d241eb80170046082c10b8519023a047c1c5838705ee0c2c246804700c201bc0ff804d00ca01d40fb803d00ba01b40f981ed05aa0b3412a833b0a22121c19484a106460c8424045278006003c002835306c6005c00f80230062082c10b8519023a047c1c5838d073e078c16782d504aa07b419d81f303ee07fc102848d094e084c11384b9013a030c05680d3010202c426084be8a6b000c007835306c6145c0978519023a047c17c839f071e0e4c11c84bf04d602bc09e80d304e6032413d815502ba05941448241072a138a298c0050022146408e811f07160e3417c84210a620dec1d3837d0706045c10e8121067214d412782bb05720ac40e681b503aa06ac15182c70342078c0cb82d5031a07b414b81f302f607dc1478205050e129c12083330a4e0f1412445358046085c28c811d023e0e2c1c6830b066a1234253805700b6014a298c003001e00441b180170416146408e811f05ee0e7c26480a1015a020425f83bd07520e3c29385308a67001400880230076085c10481f50a32047408f838b071a0b6c16e81f305aa07dc0f181ff040a0b1c0ea81cd0572093c185848d06e60bd42538115066a048410e452b80120054001800f000e004c002801106a60d541ea83d707b2008c01d8217041207d40f785150a2e04bc28c811d023e0e2c1c682f905ee0cc40a5827904e608f409e8391026e09ac098823904ce0ef41d283d107520e3c1308243049a149c1208285051a05e414a818b032a067c0d481b3055e070c0e581d30a56118422f825704a60b5c16281e503c20b2416981d70a5a0944297853104b20b6c16e81f305aa07dc0f181ff040a0b1c0ea81cd0572093c185848d06e60bd42538115066a048410e4531802e082c28c811d023e0e2417b839f084a108426480a1018e02b40698087016a136426d452f8002002c0038013000a00441a2834905ce0f5c01182170a32047408f838b070e0e341bd838107060dfc08b8235043a0bc4090848d0672011c02b806f0a22013402d8075007a014c0338487094e0bb41dc84828a5b0014011803b042e08240fa8519023a047c1c58331057e0b040ea82b9058e093c0f182cf06160b540f682dd03e609640fb847b03fe095418f848c8a57002400a80130022109c00b80230076082c10b8519023a047c17b839f04ba0b940f981ed03d2079428981d70a56111422184db016a034c06380d10a1614342358403099114ae00a800700260f541ec8023042e146408e811f07120e7c12b852904a20fec282809901de02b407980a50156036c28684d9084a136a294c0050022008c10b8519023a047c1c5838d057e0b040ea82b903b6093c0f0830b05a607ac0f882e303fe0814246837305ea129c08a833502420872293c015000e004c0088017004600e410582170a32047408f82f9073e0e541cb8527015a022404b809909ba1384221847f045e141421d83fb087214a425d80c301ae034c07980b301e2133c201850a8a53001c009801107e6005c01180330416085c28c811d023e0bdc1cf846f0a1a140406880f10796034c07980b301b2038c26784c7080608a427d45278022005c011820b042e146408e811f05ee0e7c04e80a1015612ec26284c7080611a4283451d8002002c001800f06920d2c1a98517025e04d409d818102f205cc0b6816502ba05540a6851d027e149c091823106ce0ec411d824504e20a4c0a4817702a205c40ac816b02c2058c0b4815b0516054c121814b074a09cc11c813d04d5149e000800b068a0d1c1a4834b0a3e090c146816b02c6056c0a9814b0a4a05240a8815902c205a41458177052609141d983b5076e08cc11b823b04be09cc095813d04ce04dc09845258002002c1a283470692145c09781350276050c138813d047604dc1b4836b026208cc11b82670256097a291c0010016000c0078345068e0d241a583530a2e04bc1e783cd07a20f4c11b82330472090c135828f027a05b40b2815d02aa0534290823b076e0d9c1228231052a048c0bc825f051a04ac0b5826702c604c40ad826d02a604fc0a581448a430004005834b04ea09cc09f814b04da054c098815b04ce058c095816b04be0a34091817904620a541d882448a3f00040058003001e0d141a3835307460e841d28237046608e412f826d025604c4133451d8002002c1a4834b028a09d40a5823b02a60edc0ad824502c60a4c0b5817702e1146e000800b00120054001800f000e004c008834906960d4c1aa83d507ae109c006803b0a2e04bc09a813b0a32047408f82f905ee0e7c222844708c2110421f8411081e104c20a844304ba093412182450476094412982e504e207cc0a481ed02a207a40ac81e502c20b240eb82c105720abc0d981a9033e06540c5829502f20a340b5828502c609040ad8153029609e4139823d027a0e44135823906c20d7c1d4838f09b60294056807d011212ac1ca84e28a33046c08c45178002002c1a283470a2a04a40968265025608dc1a78351046208cc12f81228a2b00040058345024e04940918233069a08c2289c00700260f5c1ec81dd0592078c12982d5082a095a288c001000a0b9c0118217091a122402b805b009d) (ReplayFast.packedGroup 6 0x8dc119823904be09b4095813104cd14ce00280110a3214741b982f505e6045410e81210a66093c15b82b90a2514d6003801307aa0f5c0e682c103aa094416383fb04a5144e000800b00120054001800f000e004c1a4834b06aa0f541eb84270076145c09e81bd036a06ac0d08197031a144c16a81ed03e60b9412e845f08ba094c12682c7055e07540d982bf035209440cf83f107de0654122823b03160a54139817902960a340a9816b02c6056a28bc0010016000c0078345068e0d4c28b812f0a5608c4091813704d604c411c836106be08dc11982670256097a294c0050022008c10b8519023a047c1c5830b091a0dcc17a82f30a660454090821c8a3f002400a84270076116c28f825d03da0b940f9452380120054001800f084e008c01d82170a32047408f838b08ba0f4c12e824305ca0b8c0f981ff03da123416a85128a3b000c00783550a3a06240c9819d034e06c40dd82ad036609340d4819f032a062c0c1817b0a45144e000800b00120054001800f000e004c0028011068a0d1c1a9835507aa0f5c28c852b0462048c1b9837b063e0bd41798115043a0484299824f0a26093421b83cf079a0f441298237046608e4163825f03aa04ac133813104da04fc28d8251057e0adc0dd81b30352067c0ca818b030605ec291451b8002002c003801306920d2c1f883ef048a08ec14b827502f60534147815502da05940ae45138002002c001800f000e004c008834906960d4c1ea83d7002e00341058517025e146408e811f05ee0e7c28e8189032606740d381b10a5608c40918525055a0abc15b81b3039606a40e9819f032a062c28981d5057e09441fd83f107de0fa4129824504760b1414a82cd02f20954146816b02c6056c0a9814b04f209cc11e813d081609ac264823901420d841af80ad00fa12aa289c0010016002400a8007002600441a583d7084e005c01d820b0a32047408f82f905ee0cc41cf852b0462048c292814902a205640b081db058e0784166825305a6095421e845f07f210e412e824505ca0a540f9817905b60a3412c816b050a11ac0b1824102b609fc0a9823f04f208f41c8839b0992135c05080ad010914ce000800b0006003c0038013068a0d2c173830306aa0f5c00b80270416146408e811f07160e3417b830b066a129c025805300e6013402d8075007e015402c806b09020c3c24d8491062e086c247451f80120054001800f000e004c002801106aa0f541eb84270046085c28c811d023e0e2c1c6851d0312064c0ce81a7036214ac118812308b610d41e9851f04ba094c126813f0a620b1c15682af03aa07040d981a9033e06540c5853304a20af415f81d3056e0b1412781e106160b4c0f581f105c607fc102848d06e60bd42538115066a048410e45338002002c003801306920d2c1f883ef048a08ec14a827502f205340b9815502da05940ae452b8002002c00480150006003c003801300220d1c1a4834b06a60d541ec8427002e00ec105820903ea07bc28a8517025e04d409d8519023a047c17c82f7073e0d341a78367076208dc11d824504e205240a8815902c214ac0a9815b02c605ac299845b087e0f4c1d2842b04ba095c126823905ca0b5c13581f303ca04f40f6851304e6075c29882af036606a40cf819503160a540bc817302da0a1c0b2824102ba0e540aa814d04f609d411e813f07220e5c13684dd0262022413380ad04c2028429784c48a67002400a8003001e00441a98355084e005c011803b0416085c28a8517025e146408e811f05f20bdc1cf8243051a05e414a818b032a067c0d481b30a66097417281f303da07a40f2851303ae14c40de82af036a09340d583d1034208e40cb826b031a04f414b827302f60a3c0b6828702ca09040ae839502aa053413d8275047a04fc1c8839704da04c413382610a5e131405080d901ea02b40798105011203c407e84dd09c214341c9846f097514c6003801307aa0f5c1ec8023042e146408e811f0716070c0e581d30a62146c12b852905aa09440f183fb04a60b1416381e103aa0b4c0e681eb057207c412782e3061607fc246451b800e004c1ea83d70046085c28c811d023e0e2c20984150a360944129824f057e0c2c0ea848d058e07fc0f182e303ce07c40f54531800e004c002801107aa0f5c1ec8519023a047c1c5838d06e60bd408a821d024214c412b8413082a146c1288253049e0afc19a81d5094e0b1c10281e305c6079c0f881ea8a63001c00983d507ae146408e811f07160e3429482d504a2078c1fd8253058a0b1c0f081d505a607340f582b903e2093c1718335040a129a299c009002a000c007800700260014008835507aa0f5c1ec803b041207d40f78519023a047c1c5838d05ee0cc4230845f08ba11fc12b8253049a0b5c15781e503860b240e581d703a6073c29682c5038e09440f082b307d20b4c0db81ad034606640c7829902fa0a44299825908f614c411e85350a720dcc18f82f504aa045416682cf043a0b54163812103da07540f981cd03ee0ae4102824f066a129a29cc003001e001400883530046085c28b812f0a32047408f838b070e0be429c82b1036a06ac0d08197031a0a5c0bd828f02da0a1c0b2824102ba0e540aa827b04e604f41358239077a0ea429382c703aa073415c824f061614dc246837503fe14440fb833b03e6)) (q (ReplayFast.packedGroup 5 0xa342988179055e0a540d9818b0352067c0ca45198002002c00480150006003c0038013000a00441a4834b06a60d541b183d507ae109c00b801f004600c401d820b042e08240fa81ef0a32047408f838b071a0be417b8331073e14ac11881230a4a05240a8815902c2147416b81e50a3e078c16782d503da0b740f9825903ee0b940ff820504ba14a422f845d08b611fc23d824f04a609341218255056e0b2418f833b03ae123425381cf04260bc411382bb056206d40d581a1032e063428d82510a5a0abc0d981a9033e06540c5818302f60a3c0b6816502ba05540a6852104760f6c1ee83e1076e0da41b58245052a05e4146816b050a058c120815b09ca054c04480c904f202b4069823d013e028405784c5097e0e9c1be838f09811486000800b0006003c0088345068e0d2c1a980170416146408e811f05ee0e7c29582310246145c09e827304ea052c13d813f02a608f409c815b072204cc0b1816b051a05e414a824507660ed4119823704be09a42908263047214bc1de83a9071e130405880d30186031c25e84690991146e000800b001e001c009801106920d2c00b820b0a32047408f82f905ee0e7c28b813d07e20fbc1f4851b048a08ec09f829704e604e40bd814b02660a3c0a9816d02b605940b1815d050e0554120827b047a108428a835b06ba0e1425c84e3013a02b404445158002002c001800f068e0d4c00b820b0a2a146408e811f05ee0e7c11b82690a6a0d5c1ac835f047209b4098826704c214bc11a84c9095e036407980e48a6b00040058345002e00341058519023a047c17b839f0a5608c409182330956097c03e8263015a14bc05084c88a3f002400a800700260f5c21381dd03ae147c12185350a66144c0e182b90396093c0e9830b0a5207fc0fb81f303da0b54298853704ba0b1422f82528a27000c007800700260d541ea83d70a3a07040de81b5035606840cb818d0a26094415e81d30a46093415781b30352067c0ca818b0a22094c16382c503aa0afc15b824f061614a40ff81f703e607b416a85368a230004005800700260d241a58517027a0fe41fb824504760a54139817902960a340a9816b02c6056a29bc009002a001400884270a32047408f838b070e0cc40f082cd05a607ac16d81f104b20b8c12e847b04aa14dc19d83750a21148e0048015000e004c1eb851d086e094c16382c503aa078415f82d3056e07ac12781f10616148a289c0010016000c007800700260d141a3834906960d4c1aa852b0462048c28b813d07e20fbc28d8245047604fc139814b02a6056c0b1816b051a05e414a818b032a067c0d481b3055e09341e783cd07a2) (q (ReplayFast.packedGroup 1 0xf64213803b0a2e04f428c825708c2110421f8411081e105412e824d0486091411d825305ca09cc0f9814b03da054c0f4815b03ca058c164816b03ae) (ReplayFast.packedGroup 0 0x40058009002a000c007800700260d241a5835507ae))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x21000000100002000400000000200000120000080000000024600000081000260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x21000000100002000400000000200000120000080000000024600000081000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xa540a9817902b60a340b581628a53001c00983d507ae0fbc1fb825104a60afc16381d48a5b00040058003001e0d1c1a98137026214b411b83610a5208e4095826b025e04b2296c0010016000c007834506a6148c094826504ce04bc095826b04be08e41af82328a27002400a800700260cf41ea83d708c2104c20a825d04a2094c17182bf03e207540f582c703ce078a295c00700260f541eb83d90a4e093c15782b9039a07540ed81e10a56095c209841504a2144c129452b801200540038013067a0f5c16a82d303c607ac16381f104a60b8c22f825c8a330004005800700260d1c1a483d507ae0f6429181290a4e093c1a78367046e08ec132812f026a04ec28c827104ae052416a815103c605640ee816103ae14841218525051a05e414a818b032a067c0d481b3055e0ae4160851504a20fec129452580220bfc17e8017022a008c08c820b042e047408f82f7073e05ac14281630482056c13f839502a608fc13c8399047a0e441c184c50142036405680f3011203c4270850b08ae141a290c009002a001c009833d07ae116c21a825d04a60b8c16281f103c207ac169451b8002002c001800f068a0d1c1a4835306aa148c09481bb036606a40cf819503160a540bc851b04860e8c1d083d3074a08dc119824d04720994156812f036209ac0d3813d033a050c0c9814903120544149815902ee05840b8816902d614740b1812b02b6097c0a98123029608c413983670475146e000800b0006003c1a2834706920d542918129051a05ac0b1815b02a6052c28d812b0a5208dc132812f026a04ec28f824d055a06c40d3819d032606241498177051605a40b0815902a20524138823b06ce0da4118823304be048a28fc0010016000c007834506920d4c1e683d1046608e412f826b024604f4118827306ce08ea28dc009002a000c007801106aa0bfc17e8017022a008c08c820b042e047408f82f7073e04b409781350276146c0a4827902a208f40ac827f0722058411f8169050a0e0c28e824102ee0e6c14984c5031203640c980f3033a03c40d3850b03621174156824c8a2f00040058003001e001c0098345068e0d241a9835507aa0f5c1ec85230252149c12783f107f210441d883b3076a0edc128825304ae08c4119823704760b54091826503c6097c09782c7025604d40ea826702760afc0988271056e04dc0a481bb027a05440d9827302b206a40a58161033e054c0b4819502b614740c5816302ee060c0b5817f02f6061c0c8819b034a06bc28b824d07a20f4c11c824304da0a3c09f816d04ea05940a6815d02a9145e0048015067a149c12782ad055606c415a81a7057a06740e98193058a06240f0818105a605e40f5828d03e2090c171845b04b91446000800b000e004c1a2834706960f6429181290a4e093c288812b0a5208dc132812f026a04ec28c82570a2e076c0ea851f056e148412283b1076608c4119825f02451486000800b0006003c1a2834906a60d54293824f0a42093429282ad048606c41d083a5034e08cc11c819d04be09ac0c98123027a0624118829306ce05dc11d817104e605ac0a5816302b6054a294c00100160d141a78351046208cc12f81228a4f000c00282ef06120bf400b811502320874105811d023e04841c5838d05ee0ce419a84a700a6016c02a805909360c3c18684808a4b000400583450692144415b812b055a06c40d3819d032606241498177051605a40b0815902a20524138823b06ce0da4118823304be048a291c00100160d140938125024608cc1a682308a4300040058009002a000c007800700260d141a3834906a60f5c1ec8441086e0f3c1e683d107a6095c1298237046608e41218517058a049412f81d30252048c0e5826504620adc0978367037609ac11d81b3027a09cc0d4814b033e054c0ca815b0316058c14a816b02f20a32288c0010016000c007800700260d1c1a4834b06a60d541ec812d025e04d409d851904ae145c0ed81d50a3605240a8815902c205a428e817702fe061c0c8819b034a06bc28f82b7037606cc0d4819f032a062c0c1817b0a2209341e783d107a608dc11c824304ce0a3c098816d04da059409f815d028a05540a5814d02a609d40ad823b02c60edc0b58245051a0a540bc45118002002c1a582ab055a0ad40d88511034e09140ce82930326062228fc00700260f541eb81cb057e074c12882c507f6094a28ec0010016000c007834706a605c4145816b0486058c1d183a502b608dc11c815304ce052c0988145027e09b228dc00100160d1c1a4814304e204f411d813706d604c413382368a2f145c0f045198002002c00480150006003c003801306920d2c1aa833d07aa0f5c2308441087e10442078413082a09741268243048a08ec128825305c609c40f8814903d605440f3815903c60584163816903aa0a2c15f8177056e0a4c15681890362064c0d3819c8a2f0bf419e81150232047419882d505a60b340f582db04aa07c412c82e308f6097228ac00700260f541ec81cd0582075412882c70826078c16a82568a27002400a8003001e001c009835507b20b2416381d703c60b0416a82b904ae0abc220824c8a23001c00982fd067a0f541eb83d9022a046408e833107e20fe4208825104a6095c15e82d503a60b140f082cd05a609540f582db03e20964171847b04b9) (q (ReplayFast.packedGroup 5 0x76c15781e103660b4c0d482a105b6067c1248259032a0f1420d818b052a05e4146816b0a4a0a140b1824104fe0e5411f84bb080a0e6404e84d7015a0212289c0070026004417f82fd07aa005c08a81190416047408f82f7073e149c12782c70a2a075415c82bf055e09440d983fd07d206a4150819f049206541f6841703160a540bc828d02d6149414281630482056c13f8153047e09e42028399047a131420580c709f2034c05d451d8002002c00480150006003c003801300220d141a3834906a60bfc17e83d707b2005c08a81190416047408f82f7073e148c0948527049e10fc21a83a307420e94215825704a608dc119823905aa0b2413281e303ae04bc28a826b057204f41578143036605240d48151033e05640ca8161031605a414a817902e605b40b2815d02aa053428e812b04be048c1188367047609cc0a5827b02a608f40ad82810722058c11f828707060de412084c5072a028426e80ad01111476000800b0692149c12782670a3a04c40bb826d052604fc0c48275032608ec0ce8529034e0adc15681b08a3f00040058003001e001c0098345068e0d241a983d507ae0f64293824f07e20fe420883b107660ed41db825104a6095c1188233046e08ec16a812303c614b412f82c7027a04ac0ea827304ce0afc0a58131056e054c156815b0362058c0d3816b033a064c0c4818102f205cc146816d048605941d2815d04720554136814d04ea04fa28bc0010016002400a8003001e001c0098345068e0d241a5835307aa0f5c1ec85230252149c127845d088210dc1e783cd07a20f4c12b8253046e08cc11c824305aa0b2413281e303ae04bc163851503aa0ae40de81b5035606840cb818d0a2e09141f883b1076e0944118823b057e048c15b825f037604ac0d98267035204c40cf826d032a04fc0c58275030605340bd8155051e05740b681648a2f004417f82fd002e045401181190416085c08e811f05ee0e7c14b817b051e05b40b2815d02aa053428b813f04da04c4133812b04be147c091814b04f608c40a9823d02b60a041c88163047e0a1c1c18379048213141ca80a101b203d405680f3020a022407880fd09ba1384286839308de12ea28bc00100160d24293824f028a09d40a5823b02a614a40ad82b702c606ec0b581b3051a06a40bc819f052a06540c545118002002c00480150006003c003801306920d2c1aa833d07ae0f6401b8527049e07dc0f98511045a145c122851b056e072c0e9851304ae0b5429081e3048614a411d8519049a117421b825d04a60b8c16281f103c207ac16945198a3214ac11881b3024606a4296819f027a0654139818b0296) (ReplayFast.packedGroup 4 0x9c40a4815102b214940b045118002002c001800f000e004c002834906960d5417e83d9022a046410e811d023e04841c5838d0672149c12781e903ca144410284a70666145c126851f048a147412185130476103c1b3825704620b5409181e30a5a14a409e82b702860ab40a481b102a2069c0ac819d02c2064c0b4818905160a4c0bb45138002002c00a8003001e001c0098011068e0d4c17e83d507ae0f6400b81150232082c08e811f05ee0e7c29181290a4e093c28981e305aa095c2228413082a110c12882530592075c16082b9055e06cc0d4819f032a062c14a8179051a05ac0b1815b02a6052c139813d0a5a048c118834f046e0994097813504d604ec11c827107520e3c0a4827902a208f413f8391047e136c1c18379016a131406980c68a27001c00983d507ae149c12781dd03ae144c11881230a5a04f4139814b02a6056c0b1816b051a05e414a818b032a067c0d481b3055e0ae4160851504a20fec12945138002002c0048015000e004c008834705fe0bf419e83d507ae0f6400b8115023200ec105811d023e0cc41cf85230252149c127834f046e09940978135027609c40a4815102b205840b4828b02ee0a4c0c48193033a069c0d882ad056e144c129843d08be10541fd843904ba095c12882e5057e0b040f981d50572))) (q (ReplayFast.packedGroup 3 0xcc40fa81ef0a4e093c28881ed05ba07cc12c82e504ba118423d825705ae14a412a82cf0a36148c15b4529800e001417e833d022a046410e803b023a047c090820907160e34198833903ea14440f682dd03e609640fb82e50406081412e84a708f60ee418f849d063a1282291c0010016002400a8003001e001c009834706920d5417e833d07ae045408c803b023a082419881f50a4604a4293824f0a2207b416e81f304b20b9412e845f08ba116c23d8253049a090c163852903aa08ec0e682b9055e06cc0d4819f032a062c14a8179051a05ac0b1815b02a6052c139813d0a5a048c118834f046e099409781350276) (q (ReplayFast.packedGroup 2 0x93c28881ed05ba07cc12c82e504ba118422f845d08b611ec12b8253049a090c16b852904aa0b3c16381d50a3609141f883b1076e0944118823b057e048c15b852d055a04f40d88273034e052c0ce81530326056c0c48163030205ac0bc828c8a37002400a800700260bf419e83d9022a046401d811d0412) (ReplayFast.packedGroup 1 0x2002c00480150006003c003801306920d2c1aa82fd067a0f541eb83d9022a046401d811d04120cc40fa81ef0a4e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x21000000100002000400000000200000120000080000000028600000081000260 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x21000000100002000400000000200000120000080000000028600000081000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x91c1248311066e125a28ec00100160054001800f000e004c0028011068e0d2c174830306aa0f6423e8017004600b410582170a46047408f838d05f20bdc17d839f022a08fc10e83830242131419c833501b2129c079804b00c603c402680650a1a010402f851d0446125c24a8313092514960048015000a0044213847d0046097401d821705ca07cc291811d023e0e3417c82f706620bec1cf81eb05b607c412c82e303fe0814246837306f60bd425383370a39147e000800b00120054007800700260014008834b07aa109c217847d0046090c12e82170a46047408f838d05f60fbc1db836704a20914118812304be04ac133813104da04fc0a2814b02a6056c0b1816b051a05e414a851f0316093c0ca830b033e06a40d981bb03820af40e982c503c20b4c0f581f105c607fc102848d06e60bd42538115066a048410e451b8002002c00a8003001e004c008834906aa0d8c217847d002e008c121820b042e148c08e811f05f20bdc1cf824d0a36141415783bd07520e3c04c80bd036602b406981a90142028c05580cb033e142c28684e709d20654206846b080a0ebc0c584cb030608f40bd828f02da05940ae815504f6149411d83db07be133a292c00100160054007834b085e090c1388273029204f40a8813702b204c40b082670a4a04ac146825f02f2048c14a823107620912294c009002a001c009800507aa0f64213847d0046097401d821705ca07cc0f68523023a0bec0e181cb03a60b140f085170a520944209825705aa0b4c0f181eb058e07c40ea82e3039a07fc15c848d0616093a294c009002a0014213847d0046097410b8523023a0bec16082bf0572075412782c70616078c24681e703fe07ac17181f08a2f00140088523023a047c1c682fb06e60bd428b811502420872293c0010016002400a800f000e004c0028011068a0f54213842f08fa008c121825d042e148c08e811f071a0be417d839f0466146c09283bd07520e3c0948265025e04d409d8271029205440ac81610a4a0a340bc8295031606540cf81a903660abc0e181cb03a60b140f085270826094416082bf0572075412782c70616078c0f381eb03e20b8c0ff848d06e60bd428b811502420872293c00b00120054001800f000e004c008836307aa0f641f98427085e11f400b8023004a00dc006825d0076082c10b82e503e6148c08e811f06620e7c12b850505a6026405e80ef05b602b406980f304b2027405180a7015202ac05f80cb019a035406f850b09ce13a425584f7045a1034235840507320e541f4842509f2133c25d83eb075a100420e84ad09fe086420484ea8a4b00540078011085e11f400b80230416085c291811d023e0be417b839f02d60a140b1824102b6054c0a5827904e608f409e8391026e04c4133812b04be048c1188395072e14942828099015a027405080ab0976131c234850c8a4b00540098523023a047c17c839f088a111c22184db09be029405680888a47046c08c45158002002c00a8003001e0d2c1a98355085e090c1b083cf076a145411c824d048a04ac157812d036604bc0d4826b033e04f40ca82730316052c14a815302f2056c146816b02c51486003801307aa0f6420a83fb04ae094416982bf03c2076c0ea451f8002002c00a800f000e004c1a483d5085e090c14b829502f6062c147819502da067c0b281a902ba06cc0aa81bb029a0adc13a82bf04760fbc128451d8002002c00a800f00220d241a5842f002e090c1058367076208ec1228273052e052c0bd8153051e056c0b6816302ca05ac143815d05020a341208155047e05e41d7839504f60a5411e818b07220654262819f01ea0a8c082824901fa0f1420d84ba8a37002c00a8003001e001c0098363085e11f4011800d042e12fc05780e70212034c07981130192032c06a811109ce13a428283af088e1044207844309560e5426f45198002002c00a8003001e0d1c1a4834b06a60d54217824306be0f341a8836907660d3411c824d046e08ec1228231055e048c0d98127035204a40cf8265032a04bc0c5826b052a04f40bc8273051a052c0b5815302c6056a28bc009002a001c00983d507ae0f64213847d04ba00ec17281f303da07a40f281c30396074c28b825305920b140eb81e10a32095c2098251057e0b040ea82b9058e093c0f1833503ce129c0f5820505c607c228cc009002a109c23e825d00760b940f981ed05aa0b4c0f181eb058e07c40ea82e3039a081415c84a7066a093a28bc009002a001c00983d507b2109c23e825d00760b940f981ed082a0fec12b825105aa0afc0f181d503ba076c0eb81e105820b4c15c81eb049e07c419a82e3040a129a28ac00100160d141a78351046208cc12f81228a2700040058009002a000c007800700260d141a3834906960d4c1ec842f048611041e783cd07a2095c11b823304720b4c09281e102520b1413281d3025e072c13582b7027a06ec0a181b3029206a40a8819f02b206540b0818b02d2060c145817b02ee0a3c0b6816502ba05540a68513048a0ec41db82310476048c13a825f027e04ac136813104cd144e000800b002a003c003801306920f54217824305260a540c4817903260a340ce816b034e058c0d8815b0372054c15a814b057a09cc12883ef04751446003801307aa0f5c1f883f904a2094c15f82c703a9) (q (ReplayFast.packedGroup 5 0x2400a800700260d241eb842708fa097401d82e503e607b40f481e50a460dac11d85150a2e094c16481d70a51145e000800b00120054003801306920f541ec842708fa097401d82e503e607b4291836b0476145420a83fb0a2e095c12882c105aa075c0f181dc8a4700040058009002a000c0078007002600441a2834706920d2c1a9835506c60f541ec8427085e11f4011824304ba00ec10b82e503e607b4291811d023e0be417b82370a3610ec21b841507f20fdc1fd8439049a095c122823b04a20b540f181dd03ae0b0428b8519055e08cc0d98125035204a40cf8265032a04bc0c58135052a04ec0bc8271051a05240b5815102c605640ad816102a60a140a58279048209cc11e813d072204dc13581310472099c1de83a90256097c0918231072e148420183830a16139c05580ad0115148600880170416148c08e811f05ee0e7c26784c50166034c063451780120054002842708fa008c12e82170a46047417d81c30a2e0ae4290824f03d60c2c0f8848d03fe0b8a28dc0010016002400a8003001e001c009834506920d2c1aa83d7084e11f412e803b05ca07cc0f681e903ca094c16481d70a5206f428c81b5046606ac09281a10252065c132818d025e04d409d851b08821044207824d048a149c11d451b8002002c00480150006003c0038013000a00441a4834b06a60f541ec8427085e11f4011824304ba00ec10b82e503e607b4291811d023e0e3417d825705aa078c16381d50a360f44218823904d604f428f823b04e6052c0a9815b02c605ac14681790a4a09141f883b10a220944118812304be04ac133813104da04fc13a814d02aa05740b2816d051e05ec0c1818b032a067c0d481b30376070415b82bd049e074c18582c503c20b4c0f581f105c607fc102848d06e60bd42538115066a048410e452580120054001800f000e004c008836307aa109c217847d002e008c121825d0076082c10b82e503e6148c08e811f05f20bdc198839f052e0a540bd818b053a0a3c0ca816d050e067c0b2824103520a8c0ae8281036605540dd814d04f6070413a823d039204fc1c881d104da0b0c09881df04ce0b44095826104be048c11883970a4a093c15b8513057e0b6c128825907fa109421084c70142031c06c80ad01a603cc04580bb01ca03c427384f90a160e0c1f58247060a08d41dd840706ee12c2292c001001200540038013000a0044174830307aa109c23e80170046097410582170a46047408f838d05ee0cc417d839f0616149416981e1058a074c15e825107fa147417a848d00ae07fc02d82e300a207c416c8259084a108426380c701a602ec27c83eb07da) (ReplayFast.packedGroup 0 0x10016)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x21000000100002000800000000200000120000080000000024600000081000260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x21000000100002000800000000200000120000080000000024600000081000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x210429)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x800000000000000000000000000000008000000000000000 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800000000000000000000000000000008000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x47408f82f905ee0cc4224839f0a3e0b1c0ea83e307ca0fc412882bf057a070c0e982af058a06cc0f081a905a6067c0ca818b0536060c0bd828f02da0a1c0b2824102ba05540a6827b04ea08f409f8139026609a41318519060a148412381f305b6096420c841f09da033c07b810b01a6041408980b501fa043426d84bb073a131a28cc009002a000c007801106a6118c23b80170046082c10b8517023a047c17b8449073e08d41b2837f0982146405880d30182031c06884b30992119428445258002002c00480150006003c0038013068e0d241a5835306aa0f541eb845308a2113c121824d04a61454097851f058e075411c826b027a149411d82730296054c0ad816302d60a340bc8527048a0fc41da8251046e0afc13381c302620abc13681b3027e06a413a819f029a06540aa818b02ba060c0b2817b051e05b2293c0010016002400a8003001e001c009800500220d1c1aa836307ae112c2298451089e11e400b802304860934129820b042e145c08e811f05f20bdc224839f0a3e0b1c0ea81cd038a0ac40da81ab0342065c0c68297052a05ec0c5828f032a05b4143819f02ca09040d4815d03660554157814d04f60ae413a823d049e04fc185826d0262099c11b835b06ba0e1426d80a5016a037405680d301e6020c06180c5018e03ac25c84c307760dfc26784c506ea0e6c26645258002002c00480150006003c0038013068e0d2c1aa83d507ae114c228844f04860934129851f058e07541f783b706d609441228237057e099c0e18131055e09b40d9813f035205140cf814b032a054c0c5815b052a058c0bc828d02d5148e000800b00120054001800f000e004c1a4834b06a60d541ea83d708a61144227801f04860934129803b041207d428a812f0a2e0474198851f058e07540e681ed05ba07cc12c85210a4614741858213049e0ae415781b30352067c0ca818b030605ec147816d02ca05740aa814d0a3208e4135813d028605240a8815902c205a414581770a4a08ec1f783b704a2091415f8293056e062415681930362069c0ce45258002002c0048015068e0d2c227824304ea09cc09f814b04da054c098815b04ce058c11b816b076a0a34122829502f11466000800b00120054001800f002600441a3835308aa113c23c8477002e082c28b811d023e0e2417b8449073e0ef41c78361098208dc04f80b101d2099c05680d301e604c404380c3018e037409b84b9097a136c09e846907c21364288839d04f6131c11e45238002002c00480150006003c0038013000a00441a3834906a60d541ea83d708a611442278477002e090c12682530416145c08e811f05f20bdc224839f0a3e0b1c0ea837b05ea148c1f883b5076e094411b823b057e099c0e18131055e04dc0d9813d035209cc0cf814b032a054c0c5815b0306058c0bd828f02da0a1c0b2824102ba0a040aa823f029a09ec13a823d027e0e6c09c826d098a04cc11c80c704d20ef41c780d304c602c411a83650981148e000800b00120054001800f000e004c008834906960d4c1aa83d707e611542298451089e11e400b8243049a094c1058517023a047c17b8449073e147c16381d5039a071415881b5035606840cb818d048a0a5c0bd828f02da05940ae8155029a148c1ad838506c20dac26d82390476029405a8275015a034c09f8093018e146427b823d08421322291c0010016002400a8003001e004c1a3834906a60d8c228844f002e082c28b811d023e0bdc1cf823704ce04c409b813d0a4608e425f826d010204fc056814504ea028413d823b047a0f7426245238016004c008844b002e00341058517023a047c17c82f708920e7c1de838f0a22052c13d8153047a056c1408163047e0a1c120839b098a028406380ad01a601f405984ab07be133a288c001001600441a48517023a047c224839f028a09cc09f823b0272144409982688a43001417882f30a39147e00480150006001c009800500220f6423184550046095c01d8217041207d40f782d70a2e047408f838b0662078c16782d503da0b740f9825903ee0b9423a81fd03fe080c103825d04aa0cf41a1831f091a0c1c17584a9065e0cb42518371064e122c090811504391476004801508c6008c01d82170a2e047408f838b03ee0b940ff825d067a123228dc0010016002400a8003001e001c009800500220d1c1a4835306aa0f541eb83d908c611542298451089e008c121824d04a6095c01d8217041207d40f782d703ca0b240eb8517023a047c1c582f706620f6c1c883e9047608f412882c1038a0ac40da81ab0342065c0c6818502fa0a440b7816702be055c13e8275027e146411c8361046e099c0988137027a09cc13d815502ba05940b6828f02f6060c0c58195033e06a40d982af03860ae415f824f03aa0c2c16381e3059e0b540f682dd03e609640fb82e508ea07fc12e8255067a0c7c24645198002002c0048015068e0d2c22782430a2a04bc135826d027a04c4139826704f608dc0aa83b502ba09140b2829702da05ec14745178236046228ac00100160d1c1198125025204b4132812b046e097c1a781230461144e0048015000e004c1ec845504ae078416682d304aa0b6c23a82588a23000400580150006003c009835308f211dc11983db07c20d9c26d823101ba048c079825f01d2098c26083650469) (ReplayFast.packedGroup 6 0x148c1b383b104760914138829702f60a3c0b6816502ba055428d82610a3a08f413d827904e6054c09e815b04d6058c11c816b050e0ef41c7828d048214940bc8395052a062c0ca819f035206cc15781c303960afc0e98251058a0fac0f082d30a260d9411a852103e60b6c12c8423083213e425d80bb01a6030a289c0150006003c008835308ee005c1058517023a047c224839f098212e405880d301851476000800b00120054001800f00220d8c228844f0a460d3c28e8513097e0ef428c45138002002c0048015000e004c00883f308c6115422980170046082c10b8517023a047c17b839f0a460d9c1d8808101ce02b407980a10156037c26284c709ee100c21085088a3300040058009002a001c009801107e6118c22a8453089e11e400b80230416085c28b811d023e0e2417b8449073e148c1a7836707620e3c28c84f7012603e40568105013a028405280ab01fe131426384db08061364284839508d212ea28ec0010016002400a8003001e001c009800506920d2c1aa83d707b211542298451089e008c121824d04a6095c10b8515025e04d409d8517023a047c1c582f90662147c16381d5039a071415881b5035606840cb818d0a460d9c1d8823b048a09c414b814902f60544147815902c20de41cb811704820874142828702420a340b1817904fe0a5411f818b05ea0bf40ca819f035206cc15781c30572072c12781d306160b1428e848d03c207cc03782d303da01d416d82d500da09642898475064a0c9c19484a08a3300040058009002a000c0078007002600141a4834b06aa0f5c1ec845508a6114422780170042008c0178233048609341298257024a082c10b8515025e04d409d8517023a047c1c582f905ee0cc41cf851f058e07540e681c5056206d40d581a1032e148c1b383b104760914138814902a205640b08169051605dc149851b04c21464288823505e20bcc1828521048e07cc14d829d03da065414a82d5033e05e40d4828d03660aa414282af0482070c15c83950396093c0e982c503c2144c169832105b6096421084c7014203d40568105011203f425d8225083a11bc12584e10632085424c848d00ee01ec03c4511802a000c007801106a611dc00b820b0a2e047408f82f708920e7c1b2837f0982131405880d3018d1496000800b00120054001800f000e004c008834b06a60d541eb845308a2113c23b80170466090c1268253024a082c28b811d023e0be4224839f0a3e0b1c0ea81cd038a0ac40da81ab0342065c0c685230762091414b817b051e146c130816b050e0a341208179072a0a5414e8247060a08d41b284c1097202c406980c28a3700040058009002a000c007800700260014008834706920d2c1aa83d507ae0f6422a845308a2113c00b8243049a094c12b820b0a2e047408f82f905ee0cc41cf851f058e07540e681c5056206d40d581a1032e0634291834f06ce0ec411b823b048a0a5c0bd828f02da05940ae81550a36149413383bd071e04c409b813d04e6052c13d8153047a056c0b1816b050e0a341208179072a0e5c14a818b053a06540cf81a9054606cc15482af03860ae40e582bf049e074c128830b058a07841698519048e144426284c706f6108428e825903e60b6a288c009002a001c009801107aa112c2318479002e008c017820b042e145c08e811f073e028406380d901ea02b406980f3020a01fc044808b011a023c04880b3017603c407e84bb044a144427c846908161422288c001000a0ba41818517023a047c1c6833107da0924288825905b607cc0fb851d04020bd424b8115062a048410e45118002002c00480150006003c003801300220d8c1f9844b08c6114422780170042008c014820b042e145c08e811f05f211241cf852307621074237824b09c20c6418d821509ce13d41c184cf08020eb41d584ad022a13ac10e821f02420efc1e184f28a330054003801300220f542258479002e082c28b811d023e0bdc1cf83eb07ea13e426380bb01a6031a291c0010016002400a8003001e001c009800500220d1c1a5835306aa0f541eb83d90896118c22a845308a2113c23c8477002e007c01180370466090c126825304ae082c10b8517023a047c17b833108920e7c28f82c703aa08c4091825f0256146c29182d50a4a0ef41c78361046e099c0988137027a050c0a4815102b205840b4828b02ee14641ee83df07c20fbc1db84db04a2091405a80dd057e0a4c06980f30386062406380d101d203ac15781930982133c0d9819d04260dec0d481a70a3a067c0d881f3032a0ab40c5829b03820a5415e817903a60a34162816b0a26058c116815b0a12054c0a582790a2208f418284c7083e091a28cc0010016002400a8003001e001c009801106920d2c1a9835507aa0f5c1f9844b08aa114c228844f08f211dc0068243049a094c28b811d023e0bdc224851f058e07540e681c5056206d40d581a1032e063411d82730296054c0ad816302d60a340bc81810312064c0ce81a703620ab40e08519048a12ac14b829500fa041c0bd829d015a044c147809f014e043c0b684c109ee05941b2815d02aa053413d8275047a04fc09c813304d2098c11a8305048e0fac1fa84f88a33002c00480150006003c003801300220d541ea83d707b211542298451089e11e400b8243049a094c12b820b0a2e)) (q (ReplayFast.packedGroup 2 0xabc0b181b302d606a4146819f02f206540c582948a3700040058009002a000c0078007002600441a4834b06a60d541ea83d707b2112c22a845308a2113c23c80170466090c126825304ae04941058515025e04d409d8517023a047c17c82f706620e7c28f82c703aa07340e282b1036a06ac0d08197031a) (q (ReplayFast.packedGroup 1 0x11442278243049a094c28a812f026a04ec28b811d023e0bdc28f82c703aa148c1b383b104760914138851b07220fa411e825104f20afc0a981c302b6) (ReplayFast.packedGroup 0 0x800b00120054001800f000e004c008834906960d541ea83d708a6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x22000000100002000000000000200040100000080000000020600000081000660 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x22000000100002000000000000200040100000080000000020600000081000660 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83450015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x820 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x820 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0xa5c0bd828f02da05940ae815504f608f420584c88a2b00040058009002a000c007800700260014008834706920d2c1a9835507ae0f641a6835106d20ecc1af83a1079a118c22a8453046208dc11c823b04860914126825304ae048c093812904ca04bc135813d04e6052c0a9815b02c605ac1468179052a062c0ca819f035206cc157803b0a260474198851504b211d412a8511049e0ae40e681d5058e078c16a81ed03e607dc172851703fa080c103825d06020c1c175834309520cbc19684a306e20c9c2458121022a0872288c0010016002400a8003001e001c0098005068e0d241a5835306aa0f5c1ec834d06a20da41d9835f07420f34231845508a6005c0118231046e08e411d8243048a093412982570246049c0948265025e09ac09e82730296054c0ad816302d60a340bc8295031606540cf81a903660abc0e181cb03a60b140f082d303d607c410582170a26047417b82fb06161444246804700c201bc0ff804d00ca01d4171804500ba01b412e8343067e12a4197849f06460c8424045118002002c0048003001e001c009800506920d541eb83d906de144c08e811f070e0cc417d833d05fa129408a8071043a01d40908069090e144228bc009002a001423180230076085c289811d05f607dc17281ff04ba0cf424645158002002c00480150006003c0038013000a0d1c1a4834b06a60d541eb83d9069a0d441b483b306be0e841e6846308aa114c0118231046e08e411d8243048a093412982570246049c0948265025e09ac09e82730296054c0ad816302d60a340bc8295031606540cf81a903660abc0e181cb03a60b140f082d30076085c10481f50a26047417d82db05ba07cc16a81f705ca078c0ff825d058e0cf40ea848d039a0c2c15c824e8a27046c08c45118002002c00480150006003c0038013000a0d1c1a4834b05ce0d4c1aa83d707b20d341a8836907660d7c1d083cd08c611542298023046208dc11c823b04860914126825304ae048c093812904ca04bc135813d04e6052c0a9815b02c605ac1468179052a062c0ca819f035206cc15781c30396074c16281e105a607ac0f8803b042e1444246833d04ba0b8c17281fb03e612240f682db064e0b5412c82cd08ea0952288c0010016002400a8003001e001c0098005068e0d241a582e706a60d541eb83d9069a0d441b483b306be0e841e6845508a608c411b82390476090c122824d04a6095c091812702520994097826b027a09cc0a5815302b6058c0b5828d02f20a540c58195033e06a40d982af0386072c0e982c503c20b4c02b81ff00b607dc02781f3091207b416d832705aa0964166847504a9) (ReplayFast.packedGroup 3 0xc2c0d5851703420dec17a8197099e0634059829701a605ec063828f02da0a1c0b2824102ba0a040aa823f04f608f41cd84c48a2b00040058009002a000c007800700260014008834706920d2c1a9835507aa0f5c1ec834d06a20da41d9835706de0d7c1d083cd089611542298017046208dc11c823b04860914126825304ae048c093812904ca04bc135813d04e6052c0a9815b02c605ac1468179052a062c0ca819f035206cc15781c30076082c10481f50a26047408f82f7066211241cf851506f60c7c12a847504b20b7416a81e3058e07540e682bf038a094415883e9036a133c0d580b30342034c0cb80c7031a)) (q (ReplayFast.packedGroup 2 0x8dc11c823b04860914126825304ae048c093812904ca04bc135813d04e6052c0a9815b02c605ac1468179052a062c0ca819f035206cc15781c30396074c162803b041608240fa81ef05ae144c08e811f05f20bdc224839f0a2a0b3416782d5058e07b40ea81f3039a0afc0e282b904a20ac412783e9036a) (ReplayFast.packedGroup 1 0x40058009002a000c007800700260014008834706920d2c1a9835507aa0f5c1ec834d06a20da41d9835706de0d7c1d083cd0896115422980170462)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x22000000100002000000000000000080110000080000000020600000081000660 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x22000000100002000000000000000080110000080000000020600000081000660 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83450015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x820 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x820 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x4844d0029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x2000000000000000000000000000000020000000000000000000000000000000 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
  have b28 : plus l z d 28 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 28 = true ↔ (∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 27 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
  by_cases h_126 : (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1)
  ·
    have b126 : plus l z d 126 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 126 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 61 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_126)
    by_cases h_62 : (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1)
    ·
      have b62 : plus l z d 62 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 61 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_62)
      exact peel_all [125,253] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b62,b126]) rfl
    ·
      have b62 : plus l z d 62 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 61 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
      by_cases h_69 : (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1)
      ·
        have b69 : plus l z d 69 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 4 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_69)
        by_cases h_5 : (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1)
        ·
          have b5 : plus l z d 5 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 5 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 4 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_5)
          exact peel_all [5,11] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b5]) rfl
        ·
          have b5 : plus l z d 5 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 5 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 4 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_5) (eq.mp a))
          exact peel_all [5,6,9,10,24,31,57,58,65,103,124,128,139,205,224,253,257] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b5,b12,b15,b28,b29,b32,b51,b62,b64,b69,b102,b112,b126,b128]) rfl
      ·
        have b69 : plus l z d 69 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 69 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 4 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_69) (eq.mp a))
        by_cases h_5 : (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1)
        ·
          have b5 : plus l z d 5 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 5 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 4 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_5)
          exact peel_all [5,11] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b2,b5]) rfl
        ·
          have b5 : plus l z d 5 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 5 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 4 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_5) (eq.mp a))
          exact peel_all [5,6,9,10,24,31,57,58,65,103,128,138,153,205,224,253,257] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b5,b12,b15,b28,b29,b32,b51,b64,b69,b76,b102,b112,b126,b128]) rfl
  ·
    have b126 : plus l z d 126 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 126 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 61 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_126) (eq.mp a))
    by_cases h_62 : (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1)
    ·
      have b62 : plus l z d 62 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 61 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_62)
      by_cases h_95 : (∃ i,(z i).2.val=30 ∧ (z i).1≠(z 0).1)
      ·
        have b95 : plus l z d 95 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 95 = true ↔ (∃ i,(z i).2.val=30 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 30 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_95)
        by_cases h_31 : (∃ i,(z i).2.val=30 ∧ (z i).1=(z 0).1)
        ·
          have b31 : plus l z d 31 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 31 = true ↔ (∃ i,(z i).2.val=30 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 30 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_31)
          exact peel_all [63,191] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b31,b95]) rfl
        ·
          have b31 : plus l z d 31 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 31 = true ↔ (∃ i,(z i).2.val=30 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 30 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_31) (eq.mp a))
          exact peel_all [5,6,9,24,31,57,58,62,65,103,125,128,153,191,205,224,252,257] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b28,b29,b31,b32,b51,b62,b64,b76,b95,b102,b112,b126,b128]) rfl
      ·
        have b95 : plus l z d 95 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 95 = true ↔ (∃ i,(z i).2.val=30 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 30 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_95) (eq.mp a))
        by_cases h_31 : (∃ i,(z i).2.val=30 ∧ (z i).1=(z 0).1)
        ·
          have b31 : plus l z d 31 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 31 = true ↔ (∃ i,(z i).2.val=30 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 30 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_31)
          exact peel_all [5,6,9,24,31,57,58,63,65,103,125,128,153,190,205,224,252,257] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b28,b29,b31,b32,b51,b62,b64,b76,b95,b102,b112,b126,b128]) rfl
        ·
          have b31 : plus l z d 31 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 31 = true ↔ (∃ i,(z i).2.val=30 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 30 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_31) (eq.mp a))
          exact peel_all [5,6,9,24,31,57,58,62,65,103,125,128,153,190,205,224,252,257] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b28,b29,b31,b32,b51,b62,b64,b76,b95,b102,b112,b126,b128]) rfl
    ·
      have b62 : plus l z d 62 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 62 = true ↔ (∃ i,(z i).2.val=61 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 61 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_62) (eq.mp a))
      by_cases h_114 : (∃ i,(z i).2.val=49 ∧ (z i).1≠(z 0).1)
      ·
        have b114 : plus l z d 114 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 114 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 49 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_114)
        by_cases h_50 : (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1)
        ·
          have b50 : plus l z d 50 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 49 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_50)
          exact peel_all [101,103] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b50,b51]) rfl
        ·
          have b50 : plus l z d 50 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 49 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_50) (eq.mp a))
          exact peel_all [5,6,9,24,31,57,58,65,100,103,124,128,153,205,224,229,252,257] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b28,b29,b32,b50,b51,b62,b64,b76,b102,b112,b114,b126,b128]) rfl
      ·
        have b114 : plus l z d 114 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 114 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 49 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_114) (eq.mp a))
        by_cases h_50 : (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1)
        ·
          have b50 : plus l z d 50 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 49 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_50)
          exact peel_all [101,103] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b50,b51]) rfl
        ·
          have b50 : plus l z d 50 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 49 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_50) (eq.mp a))
          exact peel_all [5,6,9,24,31,57,58,65,100,103,124,128,153,205,224,228,252,257] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b28,b29,b32,b50,b51,b62,b64,b76,b102,b112,b114,b126,b128]) rfl
