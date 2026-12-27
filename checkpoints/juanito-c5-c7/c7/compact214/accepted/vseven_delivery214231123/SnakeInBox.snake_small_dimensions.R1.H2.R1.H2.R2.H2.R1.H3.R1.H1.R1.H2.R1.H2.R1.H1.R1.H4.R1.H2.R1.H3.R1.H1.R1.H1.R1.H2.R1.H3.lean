import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 140204578660475)) (leaf 53286355050)) (.fork (leaf 54155709) (leaf 95119232573485))) (.fork (.fork (.fork (leaf 4440549) (leaf 1267728283084220674327277469824)) (leaf 470893077275)) (.fork (leaf 57072417) (leaf 128108474212521)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 1030033818471898054197563752480)) (leaf 452771472107)) (.fork (leaf 55614063) (leaf 113811198713999))) (.fork (.fork (leaf 4538779) (leaf 61029808201775)) (.fork (leaf 38118957065) (leaf 137997233119291))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 742796666782183246296282071052)) (leaf 442032743119)) (.fork (leaf 54893079) (leaf 102815008776219))) (.fork (.fork (leaf 4489633) (leaf 11545476112387)) (.fork (leaf 57842559) (leaf 133605898084451)))) (.fork (.fork (.fork (.fork (leaf 4424097) (leaf 1138971334737397541162416439372)) (leaf 461765157637)) (.fork (leaf 56335047) (leaf 124801751244899))) (.fork (.fork (leaf 53188935) (leaf 85214231765019)) (.fork (leaf 47380054034) (leaf 138005018534011))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 141304224686273)) (leaf 435992208065)) (.fork (leaf 54532587) (leaf 96218744414255))) (.fork (.fork (leaf 4465183) (leaf 475322802985)) (.fork (leaf 57449295) (leaf 130307497500845)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 1084492905179650891422031331382)) (leaf 457335431929)) (.fork (leaf 55974555) (leaf 120406926319643))) (.fork (.fork (leaf 4972590) (leaf 68725987057749)) (.fork (leaf 42817151055) (leaf 138003542139035))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 3 7 3 (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 965653078595662189055595044870)) (leaf 444985893593)) (.fork (leaf 55253571) (leaf 106115288719541))) (.fork (.fork (leaf 4506025) (leaf 43433863667727)) (.fork (leaf 58383297) (leaf 136903762026697)))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 1143928535577249675704961974350)) (leaf 466329117457)) (.fork (leaf 56695539) (leaf 124808194449539))) (.fork (.fork (leaf 53762445) (leaf 87421576536091)) (.fork (leaf 51004375112) (leaf 139105066262651))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 141302345244833)) (leaf 54494462076)) (.fork (leaf 54352341) (leaf 96217938927759))) (.fork (.fork (leaf 4456873) (leaf 473711993635)) (.fork (leaf 57252663) (leaf 130303738617901)))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 1059748007188411278803332268172)) (leaf 455724622579)) (.fork (leaf 55794309) (leaf 114912858284177))) (.fork (.fork (leaf 4555181) (leaf 67623924883483)) (.fork (leaf 41206341687) (leaf 138001260109979))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 871577492225609516479219892256)) (leaf 443509318355)) (.fork (leaf 55073325) (leaf 105015105904687))) (.fork (.fork (leaf 4489723) (leaf 31339772813337)) (.fork (leaf 58039191) (leaf 134705544077493)))) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 1138976170883411369896696709196)) (leaf 464718308107)) (.fork (leaf 56515293) (leaf 124806046703747))) (.fork (.fork (leaf 53565813) (leaf 85218258313243)) (.fork (leaf 48856629288) (leaf 139104127393965))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 141304358985951)) (leaf 440421933773)) (.fork (leaf 54712833) (leaf 99517815234611))) (.fork (.fork (leaf 4473315) (leaf 476933612333)) (.fork (leaf 57645927) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 1109271653573455062324326301760)) (leaf 460020114175)) (.fork (leaf 56154801) (leaf 123708011454623))) (.fork (.fork (leaf 5021876) (leaf 72018749857795)) (.fork (leaf 46173003905) (leaf 138004481728683))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 990414902064898750246649135120)) (leaf 451026428647)) (.fork (leaf 55433817) (leaf 107211444477955))) (.fork (.fork (leaf 4522453) (leaf 53332689936415)) (.fork (leaf 58384719) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 1223161534459014884902752075886)) (leaf 467805692693)) (.fork (leaf 56875785) (leaf 125908377247941))) (.fork (.fork (leaf 53959077) (leaf 89619258433539)) (.fork (leaf 51944013910) (leaf 139105067229307))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩,⟨(endC h 38 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 140204578857083)) (leaf 53823291506)) (.fork (leaf 54319569) (leaf 96216999387271))) (.fork (.fork (leaf 4456865) (leaf 472235418401)) (.fork (leaf 57105189) (leaf 129207851573347)))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 1049828770395719859609753681960)) (leaf 455456154355)) (.fork (leaf 55646835) (leaf 114912724066449))) (.fork (.fork (leaf 4538829) (leaf 62128917192783)) (.fork (leaf 39729766433) (leaf 137997233135739))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 16 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 827006209981051255601953816590)) (leaf 442301211343)) (.fork (leaf 55040553) (leaf 105015105675311))) (.fork (.fork (leaf 4489665) (leaf 29140078338053)) (.fork (leaf 58006419) (leaf 133606435217507)))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 1138976170883397857448144502860)) (leaf 464449839883)) (.fork (leaf 56367819) (leaf 124805644050563))) (.fork (.fork (leaf 53385567) (leaf 85216110829595)) (.fork (leaf 48185458718) (leaf 138005152948451))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 7 14 6 (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 141304224768221)) (leaf 437468783299)) (.fork (leaf 54680061) (leaf 98416693764227))) (.fork (.fork (leaf 4473257) (leaf 476665144109)) (.fork (leaf 57613155) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 1109271653573446052925511303232)) (leaf 458677773053)) (.fork (leaf 56007327) (leaf 120409073868827))) (.fork (.fork (leaf 5014111) (leaf 69823216607263)) (.fork (leaf 43488321625) (leaf 138004481400955))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 18 37 7 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 990414902064831194602836918288)) (leaf 445254361817)) (.fork (leaf 55401045) (leaf 106115691307167))) (.fork (.fork (leaf 4522421) (leaf 53332287332377)) (.fork (leaf 58384685) (leaf 136904835670185)))) (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 1193447346517305449837751713954)) (leaf 467537224469)) (.fork (leaf 56728311) (leaf 125907840344261))) (.fork (.fork (leaf 53926305) (leaf 88521357615247)) (.fork (leaf 51407077454) (leaf 139105067032699))))) :=
  ⟨⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 141303956250817)) (leaf 434381398715)) (.fork (leaf 54499815) (leaf 96218610196615))) (.fork (.fork (leaf 4456905) (leaf 473980461859)) (.fork (leaf 57285435) (leaf 130303739076653)))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 1074605100974805312646807699506)) (leaf 457066963705)) (.fork (leaf 55827081) (leaf 117111747322053))) (.fork (.fork (leaf 4555259) (leaf 68723570810925)) (.fork (leaf 42548682827) (leaf 138003407790235))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 911196409186092210184163819568)) (leaf 443777786579)) (.fork (leaf 55220799) (leaf 106114751783085))) (.fork (.fork (leaf 4497955) (leaf 37933755179011)) (.fork (leaf 58203051) (leaf 134706081079523)))) (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 1138976170883411369896697168012)) (leaf 466060649233)) (.fork (leaf 56548065) (leaf 124807791796355))) (.fork (.fork (leaf 53598585) (leaf 85222151577731)) (.fork (leaf 50064736314) (leaf 139104664461493))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 693292364427837485998026178580)) (leaf 440690401997)) (.fork (leaf 54860307) (leaf 101716973625397))) (.fork (.fork (leaf 4489617) (leaf 478410187567)) (.fork (leaf 57809787) (leaf 132507057823917)))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 1129071441495734758279226654792)) (leaf 460288582399)) (.fork (leaf 56187573) (leaf 123709085556881))) (.fork (.fork (leaf 52822711) (leaf 72020360470531)) (.fork (leaf 46843117578) (leaf 138004750229731))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 1015176725534081272640691126410)) (leaf 452503003883)) (.fork (leaf 55466589) (leaf 107213323526147))) (.fork (.fork (leaf 4530727) (leaf 56630687948871)) (.fork (leaf 58384753) (leaf 137997098901563)))) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 1247920940039696207939779362936)) (leaf 470624609051)) (.fork (leaf 56908557) (leaf 125909316690019))) (.fork (.fork (leaf 54122937) (leaf 91819355463811)) (.fork (leaf 52615184480) (leaf 140204577906811))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 15 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 140204578791547)) (leaf 53689057392)) (.fork (leaf 54172095) (leaf 95119232770093))) (.fork (.fork (leaf 4456849) (leaf 472101184289)) (.fork (leaf 57088803) (leaf 129207851311203)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 1044890913106860332580175134758)) (leaf 452905706219)) (.fork (leaf 55630449) (leaf 113812943986823))) (.fork (.fork (leaf 4538825) (leaf 62125695688749)) (.fork (leaf 39192829977) (leaf 137997233119323))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩,(incC true 14 28 8 (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 767577834835439091427274178582)) (leaf 442166977231)) (.fork (leaf 54909465) (leaf 103915459813421))) (.fork (.fork (leaf 4489645) (leaf 13745036271621)) (.fork (leaf 57990033) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 1138976170440675999679115264076)) (leaf 463241732871)) (.fork (leaf 56351433) (leaf 124802288115811))) (.fork (.fork (leaf 53205321) (leaf 85216110813211)) (.fork (leaf 48051224604) (leaf 138005018599603))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨(monoC true 12 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 141304224751809)) (leaf 437334549187)) (.fork (leaf 54548973) (leaf 97318390046765))) (.fork (.fork (leaf 4473219) (leaf 475457037097)) (.fork (leaf 57465681) (leaf 130307766132963)))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 1109252612881106658073752371264)) (leaf 458543538941)) (.fork (leaf 55990941) (leaf 120407194820635))) (.fork (.fork (leaf 5014110) (leaf 68727060930605)) (.fork (leaf 42951385169) (leaf 138003676356763))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨(monoC true 10 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(incC true 18 37 6 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 990405230067978467210733617168)) (leaf 445120127705)) (.fork (leaf 55269957) (leaf 106115557138605))) (.fork (.fork (leaf 4506085) (leaf 53328528777241)) (.fork (leaf 58384669) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 1158785629363652716749034913876)) (leaf 467402990357)) (.fork (leaf 56711925) (leaf 125906229502117))) (.fork (.fork (leaf 53778831) (leaf 87421577486363)) (.fork (leaf 51272843340) (leaf 139105066770555))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨(monoC true 14 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)) (by decide +kernel))⟩,⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 141303419347177)) (leaf 54628696190)) (.fork (leaf 54368727) (leaf 96218475782191))) (.fork (.fork (leaf 4456897) (leaf 473846227747)) (.fork (leaf 57269049) (leaf 130303738880045)))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 1064700371882249584611865968782)) (leaf 455858856691)) (.fork (leaf 55810695) (leaf 114912858316945))) (.fork (.fork (leaf 4555235) (leaf 67624059232283)) (.fork (leaf 41877512257) (leaf 138001528610971))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 911196409186092210183895384112)) (leaf 443643552467)) (.fork (leaf 55089711) (leaf 106113677910161))) (.fork (.fork (leaf 4489729) (leaf 33538661785629)) (.fork (leaf 58186665) (leaf 134705812644067)))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 1138976170883411369896697167948)) (leaf 464852542219)) (.fork (leaf 56531679) (leaf 124806583574659))) (.fork (.fork (leaf 53582199) (leaf 85218258542619)) (.fork (leaf 49796268086) (leaf 139104127590573))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 13 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 141304358985967)) (leaf 440556167885)) (.fork (leaf 54729219) (leaf 100617059377319))) (.fork (.fork (leaf 4473317) (leaf 478275953455)) (.fork (leaf 57662313) (leaf 132507057627309)))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 1129071441200555326253214793800)) (leaf 460154348287)) (.fork (leaf 56171187) (leaf 123709085524113))) (.fork (.fork (leaf 5218380) (leaf 72019286728707)) (.fork (leaf 46574649350) (leaf 138004616012003))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨(monoC true 11 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 1000319630567095617528907464724)) (leaf 451160662759)) (.fork (leaf 55450203) (leaf 107212249784323))) (.fork (.fork (leaf 4522489) (leaf 56628540203047)) (.fork (leaf 58384725) (leaf 136905641205941)))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 1247918824308831417896466317432)) (leaf 470490374939)) (.fork (leaf 56892171) (leaf 125909316427875))) (.fork (.fork (leaf 53975463) (leaf 89620063739907)) (.fork (leaf 52212482138) (leaf 140200686117039))))) :=
  ⟨⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 140204713140347)) (leaf 54225993848)) (.fork (leaf 54335955) (leaf 96217938911367))) (.fork (.fork (leaf 4456871) (leaf 473577759523)) (.fork (leaf 57236277) (leaf 129207986053219)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 1049843277800734667185862017064)) (leaf 455590388467)) (.fork (leaf 55777923) (leaf 114912724066501))) (.fork (.fork (leaf 4555177) (leaf 62129856897071)) (.fork (leaf 40132468775) (leaf 138001260044443))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 841863304062557166928214392852)) (leaf 443375084243)) (.fork (leaf 55056939) (leaf 105015105871919))) (.fork (.fork (leaf 4489677) (leaf 30238650343447)) (.fork (leaf 58022805) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 1138976170883411369896294056012)) (leaf 464584073995)) (.fork (leaf 56498907) (leaf 124805778268291))) (.fork (.fork (leaf 53401953) (leaf 85218258296859)) (.fork (leaf 48453926946) (leaf 138005287166179))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 141304358969537)) (leaf 437603017411)) (.fork (leaf 54696447) (leaf 99517413531813))) (.fork (.fork (leaf 4473269) (leaf 476799378221)) (.fork (leaf 57629541) (leaf 132505178546321)))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 1109271653573455062323789299776)) (leaf 458812007165)) (.fork (leaf 56138415) (leaf 123708011454609))) (.fork (.fork (leaf 5021748) (leaf 69826975162423)) (.fork (leaf 44964896879) (leaf 138004481663099))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 990414902064898750246514917392)) (leaf 445388595929)) (.fork (leaf 55417431) (leaf 106115691372719))) (.fork (.fork (leaf 4522433) (leaf 53332555767837)) (.fork (leaf 58384695) (leaf 136904835899561)))) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 1198399711211152762293703704676)) (leaf 467671458581)) (.fork (leaf 56859399) (leaf 125908377215173))) (.fork (.fork (leaf 53942691) (leaf 88521357615255)) (.fork (leaf 51809779796) (leaf 139105067163771))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(incC true 9 19 7 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 23 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 141303956283625)) (leaf 435857973953)) (.fork (leaf 54516201) (leaf 96218744217647))) (.fork (.fork (leaf 4456953) (leaf 475188568873)) (.fork (leaf 57432909) (leaf 130303739125805)))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 1079557465668652625655670014100)) (leaf 457201197817)) (.fork (leaf 55958169) (leaf 120406925860891))) (.fork (.fork (leaf 4563499) (leaf 68725987057693)) (.fork (leaf 42686259806) (leaf 138003407855771))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(incC true 29 59 9 (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 955748349207967563039883952259)) (leaf 443912020691)) (.fork (leaf 55237185) (leaf 106115288703145))) (.fork (.fork (leaf 4506001) (leaf 40133852209157)) (.fork (leaf 58219437) (leaf 136902151184565)))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 1143923699357457876775989264462)) (leaf 466194883345)) (.fork (leaf 56679153) (leaf 124807926014083))) (.fork (.fork (leaf 53746059) (leaf 85222285795459)) (.fork (leaf 50601672770) (leaf 139104933028021))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(incC true 8 16 7 (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 703197093815532109814848192524)) (leaf 441898509007)) (.fork (leaf 54876693) (leaf 102814740275227))) (.fork (.fork (leaf 4489627) (leaf 7147429601283)) (.fork (leaf 57826173) (leaf 133605897822307)))) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 1134023806189564056888371396682)) (leaf 461630923525)) (.fork (leaf 56318661) (leaf 123709085556937))) (.fork (.fork (leaf 53002939) (leaf 80823165411331)) (.fork (leaf 47245819920) (leaf 138005018271867))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 1025081454921766890906921844766)) (leaf 452637237995)) (.fork (leaf 55597677) (leaf 112711552868493))) (.fork (.fork (leaf 4538755) (leaf 57731273482311)) (.fork (leaf 58399683) (leaf 137997098901595)))) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 1252872095844639916863203786938)) (leaf 470758843163)) (.fork (leaf 56924943) (leaf 127008827564131))) (.fork (.fork (leaf 54139323) (leaf 95118829920301)) (.fork (leaf 52883652708) (leaf 140204578398331))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 140204578660475)) (leaf 53286355050)) (.fork (leaf 54155709) (leaf 95119232573485))) (.fork (.fork (.fork (leaf 4440549) (leaf 1267728283084220674327277469824)) (leaf 470893077275)) (.fork (leaf 57072417) (leaf 128108474212521)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 1030033818471898054197563752480)) (leaf 452771472107)) (.fork (leaf 55614063) (leaf 113811198713999))) (.fork (.fork (leaf 4538779) (leaf 61029808201775)) (.fork (leaf 38118957065) (leaf 137997233119291))))) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 742796666782183246296282071052)) (leaf 442032743119)) (.fork (leaf 54893079) (leaf 102815008776219))) (.fork (.fork (leaf 4489633) (leaf 11545476112387)) (.fork (leaf 57842559) (leaf 133605898084451)))) (.fork (.fork (.fork (.fork (leaf 4424097) (leaf 1138971334737397541162416439372)) (leaf 461765157637)) (.fork (leaf 56335047) (leaf 124801751244899))) (.fork (.fork (leaf 53188935) (leaf 85214231765019)) (.fork (leaf 47380054034) (leaf 138005018534011)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 141304224686273)) (leaf 435992208065)) (.fork (leaf 54532587) (leaf 96218744414255))) (.fork (.fork (leaf 4465183) (leaf 475322802985)) (.fork (leaf 57449295) (leaf 130307497500845)))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 1084492905179650891422031331382)) (leaf 457335431929)) (.fork (leaf 55974555) (leaf 120406926319643))) (.fork (.fork (leaf 4972590) (leaf 68725987057749)) (.fork (leaf 42817151055) (leaf 138003542139035))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 965653078595662189055595044870)) (leaf 444985893593)) (.fork (leaf 55253571) (leaf 106115288719541))) (.fork (.fork (leaf 4506025) (leaf 43433863667727)) (.fork (leaf 58383297) (leaf 136903762026697)))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 1143928535577249675704961974350)) (leaf 466329117457)) (.fork (leaf 56695539) (leaf 124808194449539))) (.fork (.fork (leaf 53762445) (leaf 87421576536091)) (.fork (leaf 51004375112) (leaf 139105066262651))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 141302345244833)) (leaf 54494462076)) (.fork (leaf 54352341) (leaf 96217938927759))) (.fork (.fork (leaf 4456873) (leaf 473711993635)) (.fork (leaf 57252663) (leaf 130303738617901)))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 1059748007188411278803332268172)) (leaf 455724622579)) (.fork (leaf 55794309) (leaf 114912858284177))) (.fork (.fork (leaf 4555181) (leaf 67623924883483)) (.fork (leaf 41206341687) (leaf 138001260109979))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 871577492225609516479219892256)) (leaf 443509318355)) (.fork (leaf 55073325) (leaf 105015105904687))) (.fork (.fork (leaf 4489723) (leaf 31339772813337)) (.fork (leaf 58039191) (leaf 134705544077493)))) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 1138976170883411369896696709196)) (leaf 464718308107)) (.fork (leaf 56515293) (leaf 124806046703747))) (.fork (.fork (leaf 53565813) (leaf 85218258313243)) (.fork (leaf 48856629288) (leaf 139104127393965)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 585) (leaf 141304358985951)) (leaf 440421933773)) (.fork (leaf 54712833) (leaf 99517815234611))) (.fork (.fork (leaf 4473315) (leaf 476933612333)) (.fork (leaf 57645927) (leaf 132505178579089)))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 1109271653573455062324326301760)) (leaf 460020114175)) (.fork (leaf 56154801) (leaf 123708011454623))) (.fork (.fork (leaf 5021876) (leaf 72018749857795)) (.fork (leaf 46173003905) (leaf 138004481728683))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292893) (leaf 990414902064898750246649135120)) (leaf 451026428647)) (.fork (leaf 55433817) (leaf 107211444477955))) (.fork (.fork (leaf 4522453) (leaf 53332689936415)) (.fork (leaf 58384719) (leaf 136904835899593)))) (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 1223161534459014884902752075886)) (leaf 467805692693)) (.fork (leaf 56875785) (leaf 125908377247941))) (.fork (.fork (leaf 53959077) (leaf 89619258433539)) (.fork (leaf 51944013910) (leaf 139105067229307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 140204578857083)) (leaf 53823291506)) (.fork (leaf 54319569) (leaf 96216999387271))) (.fork (.fork (leaf 4456865) (leaf 472235418401)) (.fork (leaf 57105189) (leaf 129207851573347)))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 1049828770395719859609753681960)) (leaf 455456154355)) (.fork (leaf 55646835) (leaf 114912724066449))) (.fork (.fork (leaf 4538829) (leaf 62128917192783)) (.fork (leaf 39729766433) (leaf 137997233135739))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 827006209981051255601953816590)) (leaf 442301211343)) (.fork (leaf 55040553) (leaf 105015105675311))) (.fork (.fork (leaf 4489665) (leaf 29140078338053)) (.fork (leaf 58006419) (leaf 133606435217507)))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 1138976170883397857448144502860)) (leaf 464449839883)) (.fork (leaf 56367819) (leaf 124805644050563))) (.fork (.fork (leaf 53385567) (leaf 85216110829595)) (.fork (leaf 48185458718) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 141304224768221)) (leaf 437468783299)) (.fork (leaf 54680061) (leaf 98416693764227))) (.fork (.fork (leaf 4473257) (leaf 476665144109)) (.fork (leaf 57613155) (leaf 131403384971311)))) (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 1109271653573446052925511303232)) (leaf 458677773053)) (.fork (leaf 56007327) (leaf 120409073868827))) (.fork (.fork (leaf 5014111) (leaf 69823216607263)) (.fork (leaf 43488321625) (leaf 138004481400955))))) (.fork (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 990414902064831194602836918288)) (leaf 445254361817)) (.fork (leaf 55401045) (leaf 106115691307167))) (.fork (.fork (leaf 4522421) (leaf 53332287332377)) (.fork (leaf 58384685) (leaf 136904835670185)))) (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 1193447346517305449837751713954)) (leaf 467537224469)) (.fork (leaf 56728311) (leaf 125907840344261))) (.fork (.fork (leaf 53926305) (leaf 88521357615247)) (.fork (leaf 51407077454) (leaf 139105067032699))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 141303956250817)) (leaf 434381398715)) (.fork (leaf 54499815) (leaf 96218610196615))) (.fork (.fork (leaf 4456905) (leaf 473980461859)) (.fork (leaf 57285435) (leaf 130303739076653)))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 1074605100974805312646807699506)) (leaf 457066963705)) (.fork (leaf 55827081) (leaf 117111747322053))) (.fork (.fork (leaf 4555259) (leaf 68723570810925)) (.fork (leaf 42548682827) (leaf 138003407790235))))) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 911196409186092210184163819568)) (leaf 443777786579)) (.fork (leaf 55220799) (leaf 106114751783085))) (.fork (.fork (leaf 4497955) (leaf 37933755179011)) (.fork (leaf 58203051) (leaf 134706081079523)))) (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 1138976170883411369896697168012)) (leaf 466060649233)) (.fork (leaf 56548065) (leaf 124807791796355))) (.fork (.fork (leaf 53598585) (leaf 85222151577731)) (.fork (leaf 50064736314) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 693292364427837485998026178580)) (leaf 440690401997)) (.fork (leaf 54860307) (leaf 101716973625397))) (.fork (.fork (leaf 4489617) (leaf 478410187567)) (.fork (leaf 57809787) (leaf 132507057823917)))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 1129071441495734758279226654792)) (leaf 460288582399)) (.fork (leaf 56187573) (leaf 123709085556881))) (.fork (.fork (leaf 52822711) (leaf 72020360470531)) (.fork (leaf 46843117578) (leaf 138004750229731))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 1015176725534081272640691126410)) (leaf 452503003883)) (.fork (leaf 55466589) (leaf 107213323526147))) (.fork (.fork (leaf 4530727) (leaf 56630687948871)) (.fork (leaf 58384753) (leaf 137997098901563)))) (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 1247920940039696207939779362936)) (leaf 470624609051)) (.fork (leaf 56908557) (leaf 125909316690019))) (.fork (.fork (leaf 54122937) (leaf 91819355463811)) (.fork (leaf 52615184480) (leaf 140204577906811))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 140204578791547)) (leaf 53689057392)) (.fork (leaf 54172095) (leaf 95119232770093))) (.fork (.fork (leaf 4456849) (leaf 472101184289)) (.fork (leaf 57088803) (leaf 129207851311203)))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 1044890913106860332580175134758)) (leaf 452905706219)) (.fork (leaf 55630449) (leaf 113812943986823))) (.fork (.fork (leaf 4538825) (leaf 62125695688749)) (.fork (leaf 39192829977) (leaf 137997233119323))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 767577834835439091427274178582)) (leaf 442166977231)) (.fork (leaf 54909465) (leaf 103915459813421))) (.fork (.fork (leaf 4489645) (leaf 13745036271621)) (.fork (leaf 57990033) (leaf 133606032564323)))) (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 1138976170440675999679115264076)) (leaf 463241732871)) (.fork (leaf 56351433) (leaf 124802288115811))) (.fork (.fork (leaf 53205321) (leaf 85216110813211)) (.fork (leaf 48051224604) (leaf 138005018599603)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 141304224751809)) (leaf 437334549187)) (.fork (leaf 54548973) (leaf 97318390046765))) (.fork (.fork (leaf 4473219) (leaf 475457037097)) (.fork (leaf 57465681) (leaf 130307766132963)))) (.fork (.fork (.fork (.fork (leaf 4407755) (leaf 1109252612881106658073752371264)) (leaf 458543538941)) (.fork (leaf 55990941) (leaf 120407194820635))) (.fork (.fork (leaf 5014110) (leaf 68727060930605)) (.fork (leaf 42951385169) (leaf 138003676356763))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 990405230067978467210733617168)) (leaf 445120127705)) (.fork (leaf 55269957) (leaf 106115557138605))) (.fork (.fork (leaf 4506085) (leaf 53328528777241)) (.fork (leaf 58384669) (leaf 136903762043081)))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 1158785629363652716749034913876)) (leaf 467402990357)) (.fork (leaf 56711925) (leaf 125906229502117))) (.fork (.fork (leaf 53778831) (leaf 87421577486363)) (.fork (leaf 51272843340) (leaf 139105066770555))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 141303419347177)) (leaf 54628696190)) (.fork (leaf 54368727) (leaf 96218475782191))) (.fork (.fork (leaf 4456897) (leaf 473846227747)) (.fork (leaf 57269049) (leaf 130303738880045)))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 1064700371882249584611865968782)) (leaf 455858856691)) (.fork (leaf 55810695) (leaf 114912858316945))) (.fork (.fork (leaf 4555235) (leaf 67624059232283)) (.fork (leaf 41877512257) (leaf 138001528610971))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 911196409186092210183895384112)) (leaf 443643552467)) (.fork (leaf 55089711) (leaf 106113677910161))) (.fork (.fork (leaf 4489729) (leaf 33538661785629)) (.fork (leaf 58186665) (leaf 134705812644067)))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 1138976170883411369896697167948)) (leaf 464852542219)) (.fork (leaf 56531679) (leaf 124806583574659))) (.fork (.fork (leaf 53582199) (leaf 85218258542619)) (.fork (leaf 49796268086) (leaf 139104127590573)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 141304358985967)) (leaf 440556167885)) (.fork (leaf 54729219) (leaf 100617059377319))) (.fork (.fork (leaf 4473317) (leaf 478275953455)) (.fork (leaf 57662313) (leaf 132507057627309)))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 1129071441200555326253214793800)) (leaf 460154348287)) (.fork (leaf 56171187) (leaf 123709085524113))) (.fork (.fork (leaf 5218380) (leaf 72019286728707)) (.fork (leaf 46574649350) (leaf 138004616012003))))) (.fork (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 1000319630567095617528907464724)) (leaf 451160662759)) (.fork (leaf 55450203) (leaf 107212249784323))) (.fork (.fork (leaf 4522489) (leaf 56628540203047)) (.fork (leaf 58384725) (leaf 136905641205941)))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 1247918824308831417896466317432)) (leaf 470490374939)) (.fork (leaf 56892171) (leaf 125909316427875))) (.fork (.fork (leaf 53975463) (leaf 89620063739907)) (.fork (leaf 52212482138) (leaf 140200686117039)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 140204713140347)) (leaf 54225993848)) (.fork (leaf 54335955) (leaf 96217938911367))) (.fork (.fork (leaf 4456871) (leaf 473577759523)) (.fork (leaf 57236277) (leaf 129207986053219)))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 1049843277800734667185862017064)) (leaf 455590388467)) (.fork (leaf 55777923) (leaf 114912724066501))) (.fork (.fork (leaf 4555177) (leaf 62129856897071)) (.fork (leaf 40132468775) (leaf 138001260044443))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 841863304062557166928214392852)) (leaf 443375084243)) (.fork (leaf 55056939) (leaf 105015105871919))) (.fork (.fork (leaf 4489677) (leaf 30238650343447)) (.fork (leaf 58022805) (leaf 134702322065461)))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 1138976170883411369896294056012)) (leaf 464584073995)) (.fork (leaf 56498907) (leaf 124805778268291))) (.fork (.fork (leaf 53401953) (leaf 85218258296859)) (.fork (leaf 48453926946) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 141304358969537)) (leaf 437603017411)) (.fork (leaf 54696447) (leaf 99517413531813))) (.fork (.fork (leaf 4473269) (leaf 476799378221)) (.fork (leaf 57629541) (leaf 132505178546321)))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 1109271653573455062323789299776)) (leaf 458812007165)) (.fork (leaf 56138415) (leaf 123708011454609))) (.fork (.fork (leaf 5021748) (leaf 69826975162423)) (.fork (leaf 44964896879) (leaf 138004481663099))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 990414902064898750246514917392)) (leaf 445388595929)) (.fork (leaf 55417431) (leaf 106115691372719))) (.fork (.fork (leaf 4522433) (leaf 53332555767837)) (.fork (leaf 58384695) (leaf 136904835899561)))) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 1198399711211152762293703704676)) (leaf 467671458581)) (.fork (leaf 56859399) (leaf 125908377215173))) (.fork (.fork (leaf 53942691) (leaf 88521357615255)) (.fork (leaf 51809779796) (leaf 139105067163771))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 141303956283625)) (leaf 435857973953)) (.fork (leaf 54516201) (leaf 96218744217647))) (.fork (.fork (leaf 4456953) (leaf 475188568873)) (.fork (leaf 57432909) (leaf 130303739125805)))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 1079557465668652625655670014100)) (leaf 457201197817)) (.fork (leaf 55958169) (leaf 120406925860891))) (.fork (.fork (leaf 4563499) (leaf 68725987057693)) (.fork (leaf 42686259806) (leaf 138003407855771))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 955748349207967563039883952259)) (leaf 443912020691)) (.fork (leaf 55237185) (leaf 106115288703145))) (.fork (.fork (leaf 4506001) (leaf 40133852209157)) (.fork (leaf 58219437) (leaf 136902151184565)))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 1143923699357457876775989264462)) (leaf 466194883345)) (.fork (leaf 56679153) (leaf 124807926014083))) (.fork (.fork (leaf 53746059) (leaf 85222285795459)) (.fork (leaf 50601672770) (leaf 139104933028021)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 703197093815532109814848192524)) (leaf 441898509007)) (.fork (leaf 54876693) (leaf 102814740275227))) (.fork (.fork (leaf 4489627) (leaf 7147429601283)) (.fork (leaf 57826173) (leaf 133605897822307)))) (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 1134023806189564056888371396682)) (leaf 461630923525)) (.fork (leaf 56318661) (leaf 123709085556937))) (.fork (.fork (leaf 53002939) (leaf 80823165411331)) (.fork (leaf 47245819920) (leaf 138005018271867))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 1025081454921766890906921844766)) (leaf 452637237995)) (.fork (leaf 55597677) (leaf 112711552868493))) (.fork (.fork (leaf 4538755) (leaf 57731273482311)) (.fork (leaf 58399683) (leaf 137997098901595)))) (.fork (.fork (.fork (.fork (leaf 4440533) (leaf 1252872095844639916863203786938)) (leaf 470758843163)) (.fork (leaf 56924943) (leaf 127008827564131))) (.fork (.fork (leaf 54139323) (leaf 95118829920301)) (.fork (leaf 52883652708) (leaf 140204578398331))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x244056820d00f2027405280e308b2114c10a81d9081203ac078822101fe04140868115023a04940968135048a051c126814f04a607c40ab825903e6057c19f834502ce112421a826507120e6c1a0817904da07d413a81fd0582062413e8197050a0a2410181a505860b1414b842d037a06c2252c0010016001c009801105b20dfc1968021005a07740f281cb0906035406c83330946018c0448095018e01c404880ad019e015c03c80a50156030c22c845303b210242528137025e049c08f8117021e041c115822101e203ac10a80e3041a03740ed82f9067211d2252c00b00260044157832d002e070424180d501b20ccc09f8247028e09340f7825303e20db41b781f3067e0d14224845b08160ed424044a38002002c00882d9055e0cb400b81dd03ca07ec0e08447088a0c340ed80dd041a038c10a80eb01e208841158107021e045c08f8127025e04dc09f8147049a053c0f88157076a057c1038167052209941448179032e09d413e818889230004005800f0026004416c82dd065a005c00c801b004207740f281c10386072c24180d101aa0364199843d008e01c402e806100c601a4222830d064e0d9c18581db08b2114c0f380dd08120714106844101c6126410a814101d604e409884910252088c090822d02320444084448d8002002c001800f05b20b7415181dd03ca124c07480ef043e0bb418a831f05f60cec16f81e703de076c114824901ba041409c820d021a04c408a8129023a04840928119022204241168223092203ac073821103be12341238137025e08f409381ed023e0b8c08b81e3021e0864083822b0441123600a8007002600441bf832d002e070424180d101aa0364199814904aa07cc19f848d088a0c44185849900ba020c038809100ae01e403d8449089e0f6c1f28474891b0054003801300220dfc196848301a2035406c833300c6022404a8071012202b402b807900f60274227849907ca0c3c23a83db08911246001800f03ca03c410d822103c608ac171810703da043c11f8117024e047a243c00700260d8c2478279040a121c0c6449d8002002c0048015001e001c009801105ba0d841b1832d002e07940fd802f038206fc0d7848301aa0364199849301d203bc10f838707460df41bd8373040208140f781e7050208a40c68105030a04340bf811504d604740b6812502ca04b40ae813502aa09140a3849d02b6058c0b5826902fa060c0c5827f03320a2c0d3829305321244103820907820ebc1dd83f307d607b424f84a1049204e411f8127023e045c087823303d212342238063011201c4048804700f610f41768315089d1286157814b04a2095c0f881f307720dd423b449f8016003c008848301aa0364199806d016601c405e8047016a10f41768315089d1276000800b002a000c00782d905b60a8c0ee81e501be124c07481530296092409c81310252048408c8111021208b411180f301da125c0f08217092a083406e81db093a07a411a82330456043c110811701e2086408f80eb03c6049c10a82e3025e08fc107813703da077c12383c7060a052424c8255010607cc0488079093512760008009002a003c003801300220a84157837f065a005c00c801b004200ac00681fb005e07040e181cb037e120c06a80d906660cbc186844500c6022404a80c700e2024405680cf008e013402c807500f201ec05080a5018610f41e583f307fe0f241e3845908a6082420481c505321104182844b03ae126c0f9825304aa0564126816103e205a41c0826702f606040c4827d032e0a24148820707761034227847908760d241d8837708b9126e008832d0906035406c833307220cfc224449980220a8c157832d002e07040a4824f04aa07c40f98345067e10d224ac0150006003c00882a3055e0cb400b81e50382120c06a80d90666038c24a8211042a078c0ef80eb05c603c4110822b020e08d408781e9022e0cbc08f8127025e08fc09b81ed048e0f1c0a4824f04aa07c40f9838107220cfc22384490112024403c44978002002c001800f00220b6415182af065a005c0ee81e50382120c06880d501b20ccc18f82df03b60374106849503c60b8c0f6823d047e04dc0938247023e0524127811704aa07c408781f3020e08cc1c8822b03d20884197838101e2111c0758089012a039c04880ad042201e404e81df068a0cfc21a830f0891125600882a3055e0cb400b81e50382120c06880d501b20ccc24980e90432086c11080eb0456039c08382350422043c0f481df022e0cbc08f8127025e04dc1238149049e09540f881f307020d141c8833f088e022404a8091015a01e404e8449061e10d2249c00100160b6416d81dd01be0384072821301c6078410682df01ba076a248c009002a00bc0df81ad05320a7410484070415123e003801306c20e8c1d281ff040209e4140818c891b001c0098361005e06fc0d78487031a09e40ff83b7070e081c100829304fe0a2c0cc448b8002002c16c82dd03ba079419c833d03b6079c06e822d041a088c071821b01d60852244c007002607ec0a08249029207bc0a8837d02b207fc0b0827702d205ec133448780120054003801306c200bc0df819305020664100828b07ee069c14c8208890b002400a800700260d8c01781bf035e06a40d0828d034e081414c83f90411120e06d81cf01a5) (q (ReplayFast.packedGroup 6 0x814100829d035a069c145819904fe062c0c1817d04d205ac0b1815b02a6052c2448139026204a4090811902220424116822301e603b410b84ab03de09140a384a508ea125410680dd03b60c342228089012a02440568079013a0294254845908a6126c1828409038a07cc24c8253048e056409b8161025e05a40938267023e05ec1378117030207f40878189020e09f4115819704420a2410c81a503c606ac167829b0366107a252c00b00220cb400b800d0382127402b80cb00e2033c03180bf088a0c3421744ab8002002c0048015000e004c16e82a303f612141f8849d03ce0df425581ff03be09dc0bd826702d205840ac815102921292243c00b001e001c009801106c60cb400b800d03f6070424e843d008e027c0608071015a033c031806901260334222830d085e0e84102848702fa09a40b5816302b6054c24844a38002002c0048015001e001c00982dd06c607940fd802f092603a4077821f090a0f141de849d03ce08a4119810f022e047c093812f026e128c21e81ed008e030411f8071019e04e403480cd095a052c0a9815b02c605ac134817d090e0814202848f0416066c14e81a1035a069a243c02f037e06bc0d4828d0336121a256c00100160b6416e81dd03ca12740f38143049204ec0f78241067204a40ed812101ba0464106811101c608d410a822b01d60884078448780120054003801306c200bc24283c50306123c0c584870402100c1c3820b03fe0a7413c81ad031a069c0c9828b0331121e0048015000e004c008832d004200bc0e581bf035e120c06a80d9066612141f8828104fe06340cc8279051607fc1498387040e11fc1d7841707f61162251c0010016002400a800f000e004c16c82dd05460d841b1837f03ba07940fd802f090a0f1424e81e707fe0f7c1ea83c704160814100829d035a069c145819904fe062c0c1817d04d205ac0b1815b02a6052c0a18489027604e40998131025604a40918121023604640898111046e08d4251822b03be088407880eb042a038c10680dd03b60ce418281ef048e052424c825500ba020c0f980710122015c03c849b08e91276000800b00120054003801305b20b6c1b0836303ba07940fd802f037e06bc0d48485078a0ef41b2836706f60e0c1cf833d05f20bec0ff8201040a07bc0ed81e1051a03740cd820d0502038c0c6821504f203ac0be80f104d208840b580ff02c604140ad810d02a604540a5811d0492049409c812d026a09140a3814f02ae057c0b3826502f209d40c4827d032e0a240d281ab093a07a4119810f022e047c093812f047e04dc0f6824707fe05241058151053a05640d68161034e05a41458267033205ec13f818b04ed12760048015001e001400882a3065a005c0108027005a07ec01781c10396120c06880d501b20ccc24283c5065e1114248809507960ffc056820b013a0294254829b053a116422981bd035a076420481a705220a2c1038199050a103413f820303160b4c16182c704ee10b40bd826d03a6099c0fe8169058a05840ac825904a607d40f98341067e10d2242c01103f6120c06a80d9090a066c24e81ff090e05f4134816b02c6056c0a9814b028604ec099812b0246046c08984ad03d20c5c25344ad8002002c00480150006003c003801305b20b6c16e836106c607740f281fb005e06fc11b84ad03ce0e0c1cf833d05f20bec100820503de076c0f0824901ba04e4106813101c604a410a812101d604640788111044208d407f81010466088c087821b022e078c08f82e3024e04bc11f813703da091c1f981490412054414c8159034e058414581690332099c13f817b031609da256c0010016002400a8003001e001c00982d905b60d841b181dd03ca00bc0df849301d203bc10f82290466043c08b811f024e04bc09b84ad03de0e141d083390676080410281db03c20374245820d03c6038c171821501d603c4110822b046a044408c8121025204c4120813903da12241f9818b041209fc14c8199034e0a2a256c009002a000c007800700260d841b181e503f600bc0df849301d209241238139029204c411f8151025205640908161023205a40888267046a05ec11582770442062c10c81e305c607b41f983df07aa08241028201053209fc0d3828b0331128e000800b0006003c16c82db05ba07740f280df092603a4077821f041e128c0f38229045a08cc111810f01e6045c076811f024e12ac0f78249027204c411f812902420464088823504560884078821901d6078c10a82e303c20c7c0f644ab8002002c16c82db03ba0ce419d81db03c2037410b82110419128e000800b05b20b6c0ee81e5067a0be417d81ef03b6078412480dd0272083409882110252085c09080ed023203cc0888223046a0402253c0010016002400a800f000e004c00882db05ba0d841b1832d002e07ec01781c1037e120c06a80d9065e12340f0849107960fcc1ff83df07aa0f1c104820504020a640d3828b033209fc0c5827702f6099c0b4816102b205440a484a7095202b404a844509460d9c0f344a980220cb400c801b0042070c0e5848301aa036419980a1014a11642298409038a1102253c0010016004c002801105b20b7415182af065a005c010802d03ba07940fd81c10396120c06880d501b20ccc25281e706ce0cf417c844503de076c044809501ba) (ReplayFast.packedGroup 4 0x3bc10f8485077a12740f38229020a043408a811d024a128c1768315063e0cec0f681ef047a04dc123814902a205640b0816904ce05ec24f8143049204ec09c8241047e04a40938121023e046408b8111021e0424119822d03d2088c19784a103fe09dc0c5848d02b6058c0b5826902fa12ac2438200891b054c24644a18002002c003801305ba0d840f281fb092603a4077821f093a079c1148105021a045408e8125070e0804250817d04d205ac0b1815b02a6125a250c183090e062a24fc007002600441b081fb005e06fc0d7848301aa03640a5815302b6058c0b5826902fa060c0c584ab04020a0413f818d0332061413c828b02fe07fc149826b040e05b41d783bb02ca127c0ae81550942095c1c881f28957002400a8007002600bc24283c508060e1c10581ff053a09e40d6818d034e064c1458198890f00441968017005e07040df81af0906035406c8333050209fc0c6819904f20a2c0ff8293040e0edc1dd8447089e0224048807a894700040058009002a003c0038013000a004416c82db05ba0a7c150836106c60dfc1968017003600840ee81e503f600bc0e081cb0906035406b80d90666124c07480ef043e12141e282cd093a079c1148105021a045408e8125025a04d40f084a303d20cbc24383cb07fe0f7c1ea83c70416))) (q (q (ReplayFast.packedGroup 3 0x3a4077821f090a0f141de849d03ce08a4146819b093e0c5c1b981e903fe08cc0878117023e049c097813709560804140818d04f205f4134816b02c6056c0a9814b095a07b41ff831f0416078414e81ad034e0a2c0cc827f031609dc244817b0272099c0988169025205840908159023205440888149046a091c11581ef04420ce407881db01d6037410a80e3041912b6000800b05b608fc09c8249095a07bc19d81e08957002400a8007002607ec24283bd07aa0e1425581ed03de05f411f8269027205ac12481630296056c0a9449f8002002c00480150006003c003801305ba0d840f281fb0906035406c849301d2) (ReplayFast.packedGroup 2 0x69c12381a10292066c0a8848f02b205f40b0826902d205ac133816302f6056c13b81530316052c13f8249033204e40cf823f0522049c103811f075e045c087823303d20c5c24684a2893f00040058009002a000c00780070026004416c82db05ba0d840ee81e503f600bc0df81af0352120c06a80d90926)) (q (ReplayFast.packedGroup 1 0x36424980e901de087c24283c5077a12740f38229020a043408a811d024a127c102840507be0e841d183a5041607b40f781ff04020a7411e81ad026e) (ReplayFast.packedGroup 0 0x800b00120054003801300220b741b0836303ca07ec017848301aa))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x4000002000080005000040001000090040010040000010042000260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000002000080005000040001000090040010040000010042000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x120c06a80d90666121c082810d022a047409283fb07fe105c0f68459047a01a409b80710922011c21e448b80220cb401081cb0906034406a80d90666123c105841305aa122c22c44998002002400a80070026004415082af003200340fd81c30906035406c8333090e0f941f383f9080a0e841f1848f03de069c12381a10292066c0a8828102b206340b0849304f205a4227817d04ce10ec134817b02d609dc0b1818b02b609fc0a981990296093c0cf824903e20a4409c8207047e0ec4093847b023e0ed408b81e9021e08ca24ac009002a001c009836303f600bc0df81af0906035406c8487075e0cbc10381e9052608cc0878117023e049c11f8139028205240a8815902c205a4133817b091a07fc13b818b04fe06640cf828b052208141fc8405091d1236003801306c607ec1d1837d040a07bc14582490332052c13f81530316056c0c1816302fa09a40b544918002002c00a800f000e004c002801105b20b741b181dd03f600bc0df81af0352120c06a80d9090e0bb4177831505f60cec16f81e703de076c12380dd029208340a8815902c205a4133817b0302062413e819709220814146848d03360f6c1c68281031a06140bf826b02da05940ae8495075e0cbc10381e9052608cc145810f0332045c13f811f0316049c13b823f03fe04e41c8824903e6095c0a544958026004419680170382120c06a80d90666121c24a83ad07220e4c22781f300f6095c048814b01120924223813903d208fc1198127021e047c08b449180120054003801300220abc196801703f6070424180d501b20ccc24383e507f210141d181ff04ee062c13f8199033e123c0d382910342081c0cd83af050206342498279089e05f403d8269012205ac044816302b6054c0a5824f049207c409c823f024e047c08b810f046607a41da8446891f002400a802f037e06b414c829d04120f14105448d83f600bc0df81af0352120c06a80d9090e0a34144819b034a0a040c6818502fe09ac0b6816502ba05540a6824b02760904249848d075e0cbc10381e9052608cc145810f0332045c13f811f0316049c0c1823f02fa04e4134824902d6052c0b1815b02a512360048015005e1234247849103fe125413b84030316082c13f829d033206b40d3828a892307ec01781bf035e125c0ad816302d609a40be8183031609fc0cc828b034e0a4c0d68207053a082c1fd8490892f000c007801105460abc170832d002e078c0e0848301a2035406c8333090e054c12a814b049e07cc12481f1027208fc093811f022e043c0838233045607a407c83810436111c0758089012a039c04880ad042201e404e81df067e0d14224830f08691246008832d0042072c24180d501b20ccc20b83bb08b2113c045809100f51256003801300220dfc1968021005e072c0df81af0906035406c833303fe125423a827707f6015c0c5807104fe01a40cc84590516105c1498206891f002400a8007002600bc20283a3041607fc14e8277035a062c0d3827f05160662246c009002a001c009802f037e120c06883fd078a0b54246848f07f20e8c10481ff053209dc0d3818b0516066413f448d801200540038013005e06fc1fb8387041207fc14c8277034e062c145819904fd123e00a8011005e06fc24180d501b20ccc24a848f091a11fc104805b053201c41488067040e0eec227448d80220cb400c801b0042070c0e5848301a2035406c8333090e12341f6844f00ce01ec04b8071012202b40258051010a02240518491066e1164229845108120714188831b088211240f4833f046607cc0878257022e052c08f8249024e04e411f4491800e004c00882af06fe0cb400b801d0382121c082810d022a047424881eb038e08e4221823f088e04e41c0824904a207c2247c01f0392123a24ac015000e004c008837f005e06fc0d7848301aa036419981ff08ea09dc02b8099031601c4056827f00ce02a40cc844f08fe0a2c1f78293040d124e00881fb0906035406c8487062e0dcc0f481ff046609e4087817d022e09a408f816b024e058c11f815b0272054c0a5824889230054003801300220dfc19680170382120c06a80d90666121c24781eb0476047c08b810f046607a42228063011201c4048805700b601ec23a847f07da113a247c00100220a84157832d0032006c010802903f6070c0e5848301a2035406b80d906660b5c15382a90576108c01881b7006a06c401981ad052e069c14882090516081c246819908260fbc22a827f089e07140c5807b083a060c13b809103aa05f40ff808f08fa09a41dc816b03e2058c127815b02a51236003801300220dfc24180d501b20ccc034808b00e2024402b807b08ea0dcc1f6844e8917004419680170382120c06880d501ae121c19b8327088a07a4119810f022e047c11d81eb05ae0a9c15482bb0845121e000800b0006003c16c82db05ba0b840ee81e3090e078417d82df03ce076c11480dd01ee083410c80e301d20392243c0010016000c00782d905c207740f180df01c2084c24380e901ee0862244c007002607ec09f8247028e07bc0a7837d02ae07fc0af827502ce05e413244878002002c001800f05b20b7417081dd03c603fc11480f903ce086c17c80eb03b6085406e80e304191216003801306c20d8c0c982810332080414583a50409120e06d81cf01a5) (ReplayFast.packedGroup 6 0x99c0a8816902c20562242c009002a000c007800700260b940fd802f037e06bc24180d501b2121c24e83af065e081c0f4829304660684087819b022e121408f818d024e0f541c2838703da07bc0ff823f04f204e40be824904d2052c0b5815302c6056a24ec0010016002400a8003001e001c009801105b20b7415182af05c20b941b08363065a005c0ee81e303f600bc0e081bf035e06a424180d501b20ccc2438105021a045408e8125093a08041ed83f708060f541d2838507060e1c1ec848f03da08140f781e703fe069c11e828d026e066c1238485029206340a88279092605640be816104d205a40b5826702c605ec0ad827702a609540c5814b049e07cc0c8824903e2065c09c8289047e0a440938207023e045c0878107046608ac0f480f9076a086c22380eb00c6022407380710122011c03c843d08920b7c19f81db03be0374108820c893b00040058009002a000c00780070026001400882dd05ca0d8c24180d501b2121c24e831706e60e341b282ff03d207fc0f38233021e045c08f8127025e04dc24d820507f210141ef83a1091e07b40f781a7092606840c6819b0501126e000800b0006003c00982d905b60a8c15782e105ca07740f181fb005e06fc0d781a9051a066c140818d04f205f4134816b02c6056c0a9814b028604ec099812b0246046c0898237045a03ec10e80ed093607b4248843d047e124c0f08047027207bc10b807102820db41b8833900d6052412781db04aa07c406e81f3041a118c108834503bd126e000800b00120054001800f05b20b6c17081dd03c607ec1f983ff063e123c0f081a70516066413f818b04ee05ec133816902c205640a881490282091c09c81ef02620ce409481db0242037408c820d0222038c11a8215045603ac07c821a893b00040058009002a000c00780070026004416c82db05ba0a8415182af05c20b941b1837f065a005c00c8021005600340ee81e303f6037c01781c10386072c0df81af0352120c06a80d90666121c082810d022a0474092812d026a12740ff838707460df41bd820503de079c14682450336051c140818d030a05fc135816d02ca05740aa814d049604ec24d848d051604e40cc827f0316060c0be826902d6058c0ad8153091607b41e583f307fe0c7c1e483c7091e078424b8247026e04bc093811f022e043c0838233045607a407c821b01d60854071820f041a077c06e81db061a0c142228063011202540638071012202b4067804d00b201d403c807b014a030c225845903ae12640f9825304aa0564126816103e205a41c0826702f606040c4827d032e0a24148820707761034227847908760d241bb83b108b91266008832d0906035406c833307220cfc224449780220abc1968019003600840fd81c30396120c06a80d906660524127815104aa07c40ac81f302c20e441ba816904ce05ec0c0818904fa065c1448291040e0ee41dd84770102026c04880ad010a022c051845308b211240e28409067e1102245c00100160054001800f00220b6416d82a3055e0b84196801703ba078c06f81c10906035406c8333090e08fc24581270292093c08f825503e2045c0f9810f0722041c1198497045607a410680f90702037410d844703b603ac031808905be01c404881e1008e01e410a843d041e0f1c0ef833f0891127600480150006003c003801305ca0d8c2438105021a045408e8125093a08141ef81ed047a04dc248843d008e01c402f806700de126224ec0010016002400a8003001e0b6416d82dd05c20b940ee81e303f600bc0df81af0352121c082810d022a0474092812d026a0a340cd8281031a09e40be826902d6058c0ad81530296050c09d849b0516066413f818b04ee05ec133816902c205640a88149028204e40988129024204640888109091607b41e583f307fe0c7c1e3848f03c2127410382910512065c13e8189091209d409b8179025e09940938167023e057c08b8157021e053c0838147048a07bc19c833d03b6079c06e822b041a03e4071821b01d6085224ec009002a001400882a3055e0cb400b80190036008401681fb0382070c0e5848301a2035406c8333090e04140868115023a04940968135093a07bc1238245026e051c126812f029e094c0f8812702ae09640f9811f02be045c0b3810f04ca08cc0bc826d03d209d41da8189088e09f40448095032e0a1404880ad051201e404e80a1014a069422984590356071420481d9081a11040fe8203068a0cfc21a82c3058e11241a0838903ea0b1421681bd03620a6c14b820b078a082224ec0010016000c007801300220b6416e82a3055e0b84196801703ba078c0e0836d06de0ce419e81db03ce0374116820d01f6038c10e821501da03ac10b821b042203e40ef822b020e08d408781e9022e047c093812f026e04fc0a3824d04a607c40f98345076a111c22d80c7019e030a245c0010016000c00782d905b60b7417081dd03c6121c082810d022a0474092823d047e04dc0938247023e07bc08b833906760cf408781db03c2079c08380dd0456083407c80e3043603ac10a449b80120054001800f05ca00bc0df81af090e04140868115023a04940d38293035a081c0d8829d036e126c24783f303da08f41208137092210f4023807100c601a4245449b80120054001800f00220b9419680210396)) (q (ReplayFast.packedGroup 1 0x364243849d075e0cbc10381e90466043c08b811f024e04bc09b8485040212540f683f307fe0f7c247820505220a240cb827d03120604244817b0292) (ReplayFast.packedGroup 0 0x2400a8003001e001c00982e506c20d8c0fd848301aa)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x4000002000080005000040001000090040010040000010082000260 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000002000080005000040001000090040010040000010082000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x6bc24180d501b20ccc250837d06720cf424e81ff03b6079c082827901ba04340be820d022a09a4071811d02d60854092816301d6056c0a9814b028604ec24f81ed047a090409b8129027e04840a3811902221254252815902c205a4133817b092e0a4c103848b094e09540f984a9021e045c08f8127047e04e40a0824f03e2124c0f48235045603e407980ed042e08440ef830906560cfc2298433016e02f405744a98002002c001800f00220b6c15182f3065a0cd400b802103c207040e5848301a2035406c83330942041c119822b03d203e422280f3061603b410b821103be0cac19f8453086602dc05e80ae894f0abc2508149049a05040f88139092608fc0f481270466047c08b810e894b00040058003001e004416d82a305e60cb419a8017004207840e081cb0906035406c833309420544129814903e6050409c823f024e047c08b810f020e08ac07c80f301da085c10881df06120cac19f8453086602dc05e80ae893f002400a8003001e0abc0fd84a1077a0f04171848903c6069c10d849701f205ec1158267020e05a40878161022e056408f8151024e05240978141026e04e409f8131028e0934094814f03e204840ab811902be04440b38235092a09940f4817904ea062413e819705120a44103848b0925128600480150006003c003801306c20d8c19081fb005e06fc0d7848301aa035c06c849b075e0c74197820703d20a4c118810d022a0474092812d026a1284119810f022e047c093812f026e04fc0a3814f02ae057c0b3826502f2128c0cc849f03de0df41c283a1092e07fc100820502f609d4133818902d209f40b0819702b20a240a882910292050409c823f03da0ef41e08488893f002400a8003001e001c009836106c60c840fd8247029205440ac816102d2099c0bd81810312121c102849f0316060c13b817d03fe09a41c3816b0402058c13e815b032e054c144814b0522092409c823f03da0ef41e08488890f001c009836107460e940ff820104ee09fc0c544a380120054003801306c600bc0df819f05160a4410281ad05320fe4202829d04120f1410544a18002002c00480150006003c003801305b20b6c16e836105e60c840ee81e103f6037c070821301d200bc0df849d03de09140a3814f02ae057c0b3826502f212841fc8405073e0e8c1d281e703fe080411480f70432078c17181ed047a04dc123814902a205640b0816904ce05ec13b818b04fe06640cf8291035a0a6414e8209078a082a250c0010016002400a8003001e001c00982dd06c20d8c19081fb040a0a2c0cc849f0316060c0be826902d6058c0ad81530942080425180f70452079c1bd848703fe04dc13a823d031207b413e83bd0782065c24482910511128e000800b002a000c007801105b20b6c15182af05e60c841968335002e0084011802503ba07840fd80df01c2084c07481c10396120c06880d501b20ccc078821901d6078c10a82e301c6083c0f6820d03be08f406e8309065604dc0ed82470292093c0a8825503e205640f98161067e0d140b4843304ce017404180af02f601c404880bd04ee014c02a805b00f201f405b81ff08ae0e441ba844908ce118c1ca8415039a11fc22f841903a20d0c23844a18002002c001800f000e004c16c82db05ba0bcc19081dd03c207ec06f80e1042603a41c1838703ce07fc114827701ee05ec10c826703c605a4171816103da056411e8151026e0524123449f80120054003801306c200bc0df819104fe065c100828907ee100c14881ad05320a7410483c504151276000800b0006003c16c82db05ba0bcc0ee81e106720cf40ed81e701ba08a410680f701c603c40758214893700040058003001e0b6416d82dd05e607740f080df01c2084c07480ef01ea03f411380f703ce03c417c80eb03b6085406e80e304191266003801306c20d8c0c982810332080414583a50409125e003801306c20d8c1be8385074207fc100820504ee0a2c0c5819904fd1256000800b0006003c002801105b60a8c179832d066a005c01081e10382072c24180d501b20ccc18b82ff03d208d411580f901e603b410b821103be0c241958453086602dc05e80ae89270044196801703820ed422344918002002c001800f000e004c00882d905b60a8c179832d066a005c01081dd03c207ec0e081cb0906035406c833306ca0d9c1bd82f903fe076c13c80dd02fa083413480e3042205ac10a81df02c603ac184832b02b603c422980f7014a02dc07e80ad017a02540578445086607a419f823103e6043412a8115029204741238125026e08f2247c0010016000c007801105b20b6c15182af05e60cb419a802103ba078406f81cb0906035406c83330776122c24681e9046608d4087822b022e03e408f821b024e03ac0978215026e083c12381df0292093c195825503e2114c0f983750772022c1c88091010211da246c011065a005c0e083b7088d122e00a8003001e0044190832d066a00840e5848301aa03641998063012a01c4056805b014a116420b841308fd12260048015005e06fc0d68299053a0824203820a890f0004005800700260d840fd837b07060cf40ff820103de09fc123818b029209dc0a8817b02b2099c0b48160890b002400a800700260d8401781bf03260a040cc820105160fdc0d382990411120e06d81cf01a5) (ReplayFast.packedGroup 6 0xcb419a8017004207740f081fb01be07040e5848301aa0364199849b094212341f283e707f210141d0839f07460e941f181ef03ce07fc1008485034e06840cd8281031a09e40be826902d6058c0ad81530296092409c849101fe08a407c80f7091e03c40f180eb05c608540f6820f03be0c241958453016e125405e81e9015e08c4219810d067e04540f9811d04aa04940a4823d048e04da248c0010006003c00882a1055e0bcc1908019001a07ec0e1848301aa036419984a1020a043408a811d024a124409b82470292093c0a881f102b205840b4826702f6121c0cc819f09460694103848b03da08fc093811f022e043c11981e909260ed404480b1012202f403a807b0176113c23d83b1087512160048015005e06fc0d68299053a08241e2820a891b00040058009002a000c00780070026004416c82db05ba0a8c1b182f306420cb419a8017004207740f081fb005e07040e581bf035e06a424180d501b20ccc2508205051a066c24683db07ba0fdc201838507060e1c1ec81ef03ce07fc24c818d04f205f4134816b02c6056c0a9814b049204e42428105021a045408e8125092204dc123814902a205640b0816904ce05ec13b818b0322065c14481a5091607b411f8127023e045c0878107046608ac0f480f901e603b410b849508a60cac17a81df0422083406e81db061a1114225806300e2013224ac00b0006003c00882f3065a005c00681c1094201a40528071015a010c04a842f061a1112245c009002a00bc1de83c10412082c14e8296892300040058003001e004416c82db05460bcc190832d066a005c01081dd03c2037c0e081cb0906035406c8333094204bc11e812703da047c171811703c6043c0838233045607a407c821b01d60854071820f041a077c06e832b03b6114c18680a5088a02b404a44858002002c001800f00220b6416d82a305e60c841968335004207740f080df0396120c06a80d90666126c25080ff045203e407b848f01e2078c07582e3042a07b4071820f041a077c06e83090656076c2298069011601c4048804d00f2112c224830d067e07a40f9823104aa04340a48115048e047409b823d024912660048015005e126424281a7078a06b414e820a891b00040058003001e001c009800500220b6416d82dd05460d841bf82f306420cb419a8017004207740f081fb01be07040e5848301aa035c06c8333093612841008281031a061424e817f03de09ac0b6816502ba055424680ff01f203cc24780ed03c6085c17182ab03da12440f3822901ee03c4075821501c6083c10681df01ba0c2419581db08a601a404580a5016e01c404880ad017a015c0408095015e11d421c8433067e0e2c0f982570916091c09b823d024a047408a810d046207a418684448917000414f82a1055e07ec01781bf035e120c06a80d90292093c12a81f102b60d6c0b1826102d609a40be8271030607f40c582b304fe066414581a7052606b410381b107760ee40d98477083e0ddc15b81f6891f00040058003001e0b6416d82dd05e607740f080df01c2084c0748219043603dc0758229042a079c07182f9041a03740ed448d8002002c00480150006003c003801300220b6416d82dd05460dfc1798321065a0cd401081dd03c207ec06f81cb0906035406c8333094204140868115023a04940968135048a051c0a7815702be059c1328179091a07b41de83c105c612240f181a70516066413f818b030605f4134816b02c6056c0a9814b049204e4098812902420464088848f062e0dcc1b281e903ce11d411a822b00ae03e4038821b00d203ac22982150656083c0ef448f855e07ec250848f03fe09d413b818902f609f4133819702d20a240b0829102b2081c0a8848b0292093412381f1026e124c09781e9024e08cc08f8117021d123e000800b0006003c003801300220b6416d82dd05460abc179832d066a005c01081dd03c207ec06f81c10396120c06a80d9066612841bd81e7091e081c1488289032e09f40c4818102f6099c0b4816102b205440a4824d048e07c409b812f024e047c08b810f020e08cc11581e901f20e0410d844701d6025410a80ad041e02940ef832b08a5123600a8003001e00441578321065a0cd401081fb005e072c0df81af0906035406c8333094208f409b8247029205440ac816102d2099c0bd8181031209f40cb8289093e07fc1b9848d03d208cc0878117023e049c11f81390492052c128815304ae07c40ad81f302c60e441ba816b04d205f40c1818b04fe06641458293040e0eec1dc847700da0204038809100b6022c22c8413082e11fa246c00100220a8415682af065a0cd400b802103f600bc0e081cb037e06bc24180d501ae036419984a1091a081c1498291051606b414c8199036209fc0dd818b030605f4137826902d6058c12f815b02a6095412781f303e20e441ba8381088e022404a8091015a0204052847708a60e9c1f683a906b208240fb81fd05a20ad4213448d8942122c246449f80220abc0fd802f037e06bc24180d501b2128413c827702fa062c134827f02d606640b1828b02b60a4c0a982070296093c245824903e204e411f8127023e045c087823303d20c5c249449d8002002c001800f000e004c00882d905b60b7415182af05e60c841968335002e00840ee81e103f600bc0e081cb037e)) (q (ReplayFast.packedGroup 4 0xb74151836305e60c840ee81e103f6037c01781bf035e06a424180d501b2126c18b837306ca07a40ff81e70942077c107821501d603c407b82290466043c08b811f024e1214102828d033605240a8815902c205a4133817b04ee062c0c881970512069424f83f708060e1424c848b03de06340f68279047e05f409c8269049205ac0a5816302b6054a24fc0010016002400a8003001e001c009801105b20b6c16e82a306c20d8c179832103ba078406f802f037e06bc0d4848301aa036424d837306ca07fc0f384a103be083c10a80eb01e203dc1148485040a0a340cd8201050209fc0c68199093a0a2c0f781a7093e07b41de83c109111216000800b00120054001800f000e004c00882d905b60b74151836105e60c840ee81e103f6037c24180d501b2126c18b837306ca07a40ff81e70942077c107821501d603c407b82290466043c08b811f024e04bc09b83f9080a0e841d2848503de08040d38247034205240cd8151050205640c6816104f205a40be826704d205ec0b5848702c606640ad819f02a606940a5848b049207b409c823e8943001400882a3065a0cd400b80210382072c24180d501b20ccc250849b05fe0c24195843308a602bc05e80b6893700040058009002a000c00780070026004416c82db05ba0a8c1b082f30642) (q (ReplayFast.packedGroup 2 0x1c009801105b20b6c16e82a306c20d8c17981dd03c2037c01781bf035e06a424180d501b2126c18b836503d2079c25081df041e085407580f101ee08a4119810f022e047c093812f026e1214102828d0336127c12381ef070a0804140818d0939127e000800b00120054001800f000e004c00882d905b6) (ReplayFast.packedGroup 0 0x40058003001e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x4000002000080009000040001000090040010040000010002000260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000002000080009000040001000090040010040000010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x182f1001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x8000000000000000000000000000000080000000 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x4e408c81210252090409d81430296054c0ad816302d605cc0bd8277031606440cb8497040209fc2488199034a0a2c10283f9080a0824105829d052d125e0048015000e004c1b183bf078600bc1fb8403074a08241058205053a0a2414b81a4893300040058003001e004c00882d905ba0a8c173832d004207740f180df0396120c06a80d701b20ccc247819f0332064c0c68499062e0dcc18e836503d207fc22981e704f20cac0be81df02ea083c0b6821502ca03ac0ae821b02aa03e40a6822b028a122c09e81db04860374095820d0246084408d8217022603b411b821d045a03ea24cc0010016000c00780070026004416c82dd05460b9c1b0832d03ba078c06f848301aa0364199844900ca01e403880910086020c0448499075e0cbc10381e90462043408a811d024a08f409b849b040209fc0c5818302fa05d40b6816502ba05540a68145027a090c09581230236044c24e81df041e0854075821b01f203fc24b823303fe043c13b811702f6047c0b9812702d608fc0b1813902b6054c0a5824903de0cf424481e6893b0044151832d002e0704184832b0865126e0048015000e004c1b183bf078600bc1fb8403074a0e141c38209041608140f781ff053a091c14b8149051e05441438159032a05840c78169031205c413a8178893300040058003001e001c009801105b20b7415182e706c20cb4010800d03ba078c06f81cb0906035406c833308a60cac17a81df041e0854075821b01f203fc082810d022a0474092823d026e125c0ff827902fa05d40b6816502ba05540a68145027a090c09581230236044c24c8201070a0e0c0f3842f091608aa24cc0010016004c00882dd065a005c0e0827f031609dc0bd817302d6058c0ad8153029612640f38367067a11140f781e9049208cc09c810f047e045c093811e8933002c009849306ce122224bc0010016001c00982dd06c200341c3837d06f6080421781e704fe08ac0c5848b030605340be815502ea05740b68164892b000400580150006003c0038013000a004416c82dd05460b9c1b08363065a00840ee81e301be072c24180d101aa03641998487033612340d383d906d20c0c188830f0402079c1408229031a04140868115023a049411e8137092607fc1d1837d040a07bc145819904fe062c0c1817d02ea05b40b2815d02aa0534125813b048204a40908119022212542478289032e09f40c4818102f605cc0b5816302b6054c0a58249027208fc093811f022e043c0838233045607a407c832f0436114c075832b042a083c0ef44938002002c00480150006003c003801300220b6415182e706c60efc1e1832d004207740f180df005e072c24180d501b20ccc13c817d02ea05b40b2815d02aa05340a2813d048604ac091811b0226124c10680dd03b60ce40f782470496052409d8151048205640948161024205a408c8171022205e413a818904fa065c0ce8495091e0a24248820502720fe4202823f0412082c093829d023e0a5c08b828f021e081c08383af0456114c07c832b0436077c0758215041d1256000800b0006003c00882d905460b9c196801703ba078c06f81c10906035406c80a5016e02b405e8095015e12540ef820f042a03ac10d80f9045608d40f4832f0889125600882a3065a005c0e0832b0865124e001800f00220a8c173832d002e078c0e0848301aa036424680e3042a03ac10d80f90456041c0878117023e049c11f8139028205240a8815902c205a40b8817904ea062413e819709220a442478207014a02dc1d780ad017a0254057844503d208dc11680fb043a03b410b821103be0cac2194491800e004c1b1819f05120664102827f0742062c0f78277049205ec0a5817302a605ac0b1815a891f002400a8011077e0f0c1968021005e072c24180d501b20ccc24681a50522081c1d78459082e104c1058209053a0a5a246c009002a0efc1e1802f037e06b414c829d0412101c105448980220a8c1968017004207040e5848301aa035c06c8333091201c4021848d03be0c241958433010602bc04880bd00f202dc224831d08a51236000800b00120054001800f000e004c00882d9055e0b9c1b183bf065a005c010800d03ba078c06f802f0382072c0df848301aa0364199820f042a03ac10d80f90456041c0878117023e049c11f8139028205240a8815902c205a40b8817904ea062413e81970916076c21780dd06da0dc41d0820d040a0844144821701da087407d822d021208dc08881e902320c5c1978121089204a403c80c904820244067813b0112022c0628143088e11640a5825104ae07c40f983b508ca081c20a829105320822245c0010016004419680170382120c06a80d906660ce40f7824b0276090409481210232044411a81e9062e0cbc1868449088a01e40488088891300040058003001e004416c82a305ce0cb401081dd03c6037c0e5848301aa035c06c833300ca01a42248317063a07a42298237065608b40ef80fb041e087410a80ed01d6085c10d821101f2083411580dd046a076c0888339023207bc090824b025204ec120448780120054003801306c60efc01781bf035e06a40d0828d034e081414c83f9041112160048015000e004c1b08363077e0f0c01783f307fe0f7c1ea820904160814100829d04fa0a5c0cb81a50511120e06d81cf01a5) (ReplayFast.packedGroup 6 0x83c10681df01ba0c24195849d03b6124c02e80af05f20ce417e8071017a07bc0248057016e091c21f847508a6115c0a4841907f20ebc0a8820b0412081c0ac829d02c20a5c0b4828f02e206740bc819704ea09f40c4448b8002002c00a8003001e001c009800500220b6415182e705d20bac1b08363065a005c0ee81e301be070424180d501b212340d3849507b60e34100839d07460df41c98391040a07bc0f9828b033209fc0c5818302fa05d40b6816502ba095c0a58249027204c4094812102320444084822d0916079419081ed047e049c08f8117021e041c119822b03d203e419784470436025407580ad042a0274107849d03bd122e000800b00120054001800f000e004c002801105b20a8c15782e705d60dfc1968017005607740f180df0382120c06a80d9092a0f6c1c7838d0442088c115821b020e08d4075810f03d2085408b832f088e038c107811f00c6025410681df024e01c405680dd025e08fc0268059013a076c09b81ed060a0c3412383cb07fe112c21a824f03ae11e41a481f08933000400580150006003c003801300220b6417382e905d60d841b181dd03c612340d3849507b60804179831f06760b7c0f281ed03de076c06e820d01c603940748219044208ac083810f022e047c093823f027209240a5815302b6058c0b5817302f606040c4827d032e125c0ff83a3072208140f9828b04ae06640ae827f02ca062c0b6818302fa05d224bc009002a001c009836106c60efc1e1802f091a069c24a83db040209dc248818b034a09fc0cc828b040a0fe4202820904160a7414b44958002002c001800f000e004c00882d905ba0a8c15782e705d20bac1b08363065a005c0ee81e30382120c06880d501b20ccc24681a7092a079424b81ff070e0e8c1be837b06e6080410281ef03ce0a2c0cc827f0316060c0be817502da05940ae8155029a092c09d849903da0904094812102320444084822d0446086c07580e709160b7c0ed80dd041a038c10880e503be03a410c82210456041c11a810f03d2045c197811f024e08fc09c82490296094412b81f103e60e041a284470112025404880ad00f20274224830f0869122e000800b0006003c00882d905b60b9c196801703ba078c06f80e10382120c06880d501b2078421e82130916011c074831100e208640318221045608d40f4832f08891266000800b002a000c007801105b20b6c15782e7065a005c0ee81e301be03840e0848301aa0364199831f078e12140f084490312084c03c818101d202440bd8219011205cc110816b0456058c083815b021e054c08b814b023e09240938139025e04c409b8129048e0484127811903e2044411a81e9065e0e0422344978002002c001800f0026004416c82db05ba0b9c19681dd03c6120c06a80d90666125c0be817502da05940ae8155029a12640f3836506d20cf417c82fb089207bc0ed81e100ca0374038820d008e038c21e8215090a03ac0c4821b04ea088c0bc810102e2041c0b4810f02c2045c0ac811f02a2049c0a4812f048e04da24cc0010016000c00782d905b60b9c17581dd03c6037c070849903da0c7c24281e10312084c13a80e902f208640b8822102d208ac0b0810702b2043c0a881170292047c0a08127027204bc09881370252091c09081ef02320ce408881db02120374116820d0446038c10d80eb04291266000800b002a000c00780070026001400882d905b60b9c1b081dd03c6037c070848301a2126419483c707b20c0c188830f0402126c0f0843d0426011c0748071043201a4110848f0456041c0878117023e049c11f8139028212440a4819702a209f40ac818902c209d40b4817902e1126e000800b0006003c00882d905460abc173832d002e07740f181c10906035406c833b05be07bc0ed824b01ba04ec106824101c604a4072812101d2046410c811104420424115822d020e08d4111810f03d2086c08b832f088a03ac08f809501ce049c0568211047e02740ef8139086a09240a5825104ae07c41a281f28933000400580150006003c003801300220b64173837f065a005c01081dd03c607040e5848301a2035406c8333093207a418b832f0892019403c80a300e20244056804700ae02240458097088a111c1938367061a11640ed80dd041a038c07280e901de086410f8221045208ac0828107021a043c08a8117023a047c0928127047a08fc09b8139028205240a8815902c205a40b8817904ea0624242843d05da0c5419d844f081e0f941d58207093611d224bc00700260d84243819b030609e40c5818d03220a040cb849704011266000800b0006003c16c82db05ce07740f18145027a090c09581230236044c11b822d0446086c075848b03c20cec16f81ef03b6092c06e813b041a0904071812901ca048407481190432044411082350455122e000800b0006003c16c82e703ba078c06f80e10426085407480e30432083411080dd0456122c0ed44958002002c00480150006003c003801300220b6416d82dd05460b9c175836106c60efc1e1832d03ba078c06f80e1005e120c06a80d9066612340d3833505e60c840f081ed042603a410c80f701fa125424c808b016e024405e8079015e112424e831706e60d940ef81e903fe079c1078229042a08cc075810f0436045c07c811f0456049c11a823f0222)) (q (ReplayFast.packedGroup 4 0x84424e81de890b00040058003001e001c00982d905b60b7417382e903ba078c24c81e706f60cf417c82fb03fe07bc0ed81e101ba0834071821501d6086c190848503ca06241118275020205e40838171021e05a408b8161023e05640938151025e05241238136893300040058003001e0b6416d82e705d20bac0ee81e301be038424c81e1042603a410c80f7045204140868115023a049424581ff090e07b4190848503ca06241108275045605e40838171021e05a408b8161023e05640938151025e052409b8141048e04e40f78131067204a40ed812101ba0464106811101c6042410a822d01d6088c10d4487801200540038013000a00441578361077e0f0c1968017005e070424180d501b2123424a83db071a080411e8137090e08ac083810f022e047c093823f027205040a4815102b205840b4817102f209d40c4827d032e125c248817b034a0a440b9820702d60ebc0b1815b02a609540a5824f03e6050c0f883e902760824120829702520a74090820b02320fec088848f046a02940f480ad076a025422344878002002c00480150006003c0038013000a004416c82a305ce0ba41b0837f077e0f0c196802103ba078c06f802f0396120c06a80d90666121c0cd849507b60e341008281031a03e4110821b03ca03ac19a821501c6) (q (ReplayFast.packedGroup 2 0x36424681a7092a0f6c1c682010932079c1b3837b073e0cf417c82fb03fe08140f781db03c20a2c06e8199041a09fc071818b042a09dc075817b043605cc07c816b01fe058c0ad81530296092409c848503da08fc093811f022e043c0838233020207a407d8223065e111410e81e5012a03b40568217013a) (ReplayFast.packedGroup 1 0x2002c00a8003001e001c009800500220b6416d82dd05460b9c17482eb06c20d8c196801703ba078c0e0848301aa))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x4000002000080001000140001000090080010040000010002000260 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000002000080001000140001000090080010040000010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x53e)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x2220 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x79c1bd8383073e0be417d81ff040208140ed81e1051603740cc820d04fe038c0c5821504ee03ac0bd821b02e603e40b580ff02c604140ad810d02a604540a5811d0492049409c812d026204d409482450242051c08c81110212040c24c81ed0642121c0f28189044a09d410e817901da05c410b8169042205840ef8159067e094c0f944998006003c00882a305ce078c11e823f026e049c123811f0292045c12a810f03e6041c19f810103be03ec108821d01da085a246c0010016000c007800500220b6416d82a305ce0bac18982ff0646005c01081dd03c6037c07081c10396122c11781e1042603a410c80f7045204140868115023a04940968135048a051c2468499066a0c8418381ed048204a409081190222126c1248139047e049c08f8117021e041c119822b03d203e4222821b012a03ac0568215014a083c229832b03bd126e000800b00120054001800f000e004c002801105b20a8c15782e706c20dfc1df83c306020c4c17f8323002e008401581dd03c6037c01781c1039612240be817502da05940ae8155029609440a9825703e2056c0f98163067e05ac0ef8173041e05ec10a818101d6062410d80f9045608d40f4844500c6025403880ad008a013402c80a508961164229841b03ae0f7417b820b040210c414e827d0686065c23c819d081a10441038209052e0a3a24cc003001e001400882e905d60c4c17f801703820794110822b020e043c08b811f024e04bc09b849702b6058c0b5817302f606040c4848703da10f41208047025201c4090806302321114088823503d1125e0a9814b092d1236000800b002a000c00780070026004416c82a305ce0ba417581dd03c6076c06e820d01c6124c10a81ed01d60f2c1908487043607942468189044a0dec10e81ff01da09d410b8179042205c40ef8169067e05840f9815904a51216000800b002a000c00782d905b60b7417382eb03ba078c19c833b067a076c0f081e701ba08340718493042a07b407583cb0642123410d44958002002c001800f00260b6416d82dd05ce0ba4175801d03ba078c06f80e10906034419381c706ce079c24581e1042603a410c80f7045212540f68321090e07940c48221030208ac0bd810702e6043c0b5811702c6047c0ad812702a604bc0a58137092e07bc19c81db090a037410d820d01d6085407144978002002c001800f00220b6415182e703ba078c06f82470492052409c8255026207cc094833f0242077c08c820f0222085408480eb045a088c10d44958002002c001800f00220b6415182e703ba078c06f848902fa05d40b6816502ba05540a68493041a03740ed830d067207a40f782330496043c09d81170482047c0948127024208fc08c81390222092411a814b0456095c07c81f304360cfc07581df042a083a249c003001e004415182e703c612240be817502da05940ae8155029a038c10a80eb043603e41158107021e045c08f8127047e04e40a081490926062c24a81ef0496092409d814b0482095c09481f302420cfc08c81df022208440848217045a03b407d821c892b001c009836106c6123c0d3838507420804102827f05160662249c003001e001c009801105460b9c0f1848902fa05d40b6816502ba124409d82410252048408c8111021208b407d821d01da085c10881df067e07cc12a825702b6052c0b1824902d607bc0b9837d02f609dc0ff4491800e004c244817d02ea05b40b2815d02aa05340a1824b029607bc0a9837d02b607fc0b1827702d605ec0b9448f801200541df83c3005e06fc0d68299053a0824203820a890b000c007800700260ba40f28223045a04240888119024204a40988139028205240a8815902c205a40b88179090a121c0c4818104ea05ec0ff817306fa05ac0f781630492056c0a9814a890b000c007800500220bac18983230032006c01081c3039612240be817502da05940ae81ed087a09040238485027601c40e2814300c201a40a5845904ae10240f9833f088112360058003001e001c00982e9001a0794111822d0212044408c8121025204c409c8141029205440ac816102d205c40bc848d012201cc03b842f087a0df424381ff031209d2246c00500220c4c17f8323002e006400d80210382070c0e5848902fa05d40b6816502ba0214044808b088a116422981e9038a102411b844102260cfc08d81f30246095c095814b0266050c09d448b8002002c001800f00220b6415182e705d20bac0ee81e3091205f40ba816d02ca05740aa814d05e60c7c19d82df03ca07b40f781db0496037409d820d0482038c09480e5024203a408c821902220884084822b045a041c111810f0436045c075811f01ce049c108823f03be04e419f824903e6095c0a5448980120054003801306c20d8c1df83c3005e06fc0c1818b0322065c244829d041610142018407040a0804104827f053206640d3828a8913001c009836106c606b40d381a10336122410283a3074a07fc100827905020632244c009002a001c0098361077e0a2414581a503320a5c13f820907ee0802243c009002a001c009836106c60efc1e1802f07e60ffc1ef83d50412082c1028201053a09f414b8197034a0a22242c00700260014008837f06260c8c01081cb0906035406c804700ee01c40488069010e114c198832f0885120e06d81cf01a5) (q (ReplayFast.packedGroup 4 0x7bc125813b092e079419081ed048208fc09481390242092408c814b0222095c11a81f304560cfc07c81df0436083c0758214892f00040058003001e0b6416d82dd05ce0bac0ee81e301be038424180d501b212240be817502da05940ae8155029a125419781e9090a079c24581e1042603a410c80f7045208cc0878117023e049c0978137091e083406e81db067207bc125813b0442125c115815b046a058c088816b023205cc090817b025206041208189090e07b2247c0010016002400a8003001e001c00982db05ba0b9c17482eb06c2078c24180d501b2123c24a83af065e081c0f48291033e066424281e7091607840718493042a07b407583d50642086c10081e504fe088c0c5822d092208dc09d81130266046c0958122890b00040058003001e001c00982d905b60b9c1b0836303ba078c24180d501b2123c24a83af065e081c0f4829106f60e0c1cf833d05f20bec0ff8201040a07bc0ed81e1051203740cb820d04fa038c0c4821504ea03ac0bc821b02e203e40b480ff02c208cc0ac810f02a2045c0a4811f048e049c09b812e892b00040058003001e001c009801105b20b6c16e82a305ce0ba4175836106c607740f1848902fa05d40b6816502ba05540a6848f034e125424281ef049604ec099812b0246046c089810b091a) (ReplayFast.packedGroup 2 0x2002c001800f00220b6416d82dd05460b9c17482eb03ba078c06f80e10906035406c848902fa05d40b6816502ba05540a68495065e07a424281e70916078410980e9043203dc1148233021e045c08f8127091e083406e81db0672)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x4000002000080001000240001000090080010040000010002000260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000002000080001000240001000090080010040000010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x53e)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x2220 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x12560048015000e004c15182af06c20d8c1f083d70402081424481a70516066413f818b092a125c124849303de077c1be81ff04ee05ec0b9816b02c6056c0a98255049e07cc1a281f0892f00040048015001e001c0098011053e0a84157836106c60f441e783e107ae0804102848301aa036424481a70516066413f818b030605f40ba816d02ca05740aa814b04a2054c12b81f102b607cc0b1826106be0d1c0b5817302f609bc0c0827703fa06240ff82b304fa0e440cb8289034a0a440d5848d040e06cc1dc83bb083e11dc15b80b303ee02f41d880b908e512560048015001e001c009801105460abc1b0836307a20f341f083d70402081424180d501b212240d3828b033209fc0c5818302fa05d40b6816502ba055424881df0926052c128815304ae07c40ad81f302c605ac0b9817b030209dc0c481ff04fa0e441ba819708d60a240538291015a081c04d83b9077611da249c0010016000c00782d905b60b741a881dd03c2121c0f38143049204ec0f78241067204a40ed812101ba046410681110422042410b822d01da088c07944918016002400a800f000e004c00882af06c20d8c1e883cd07c20f5c00b8201040a070424481a70516066413f818b092207fc13b827502f606240b9827d02d6065c0b1828902b60a440a98255040e052c12781f3028609240f8833f027607bc120836d06de04a4230812100fa04640488111011a08d422d83b503d112460058009002a000c007800700260044157836106c60d441e883cd07c20f5c0068201040a12240d3828b033209fc0c5818302fa05d40b6816502ba0554243837d03de09240a582510922095c0f8830503e60dd4217833f08c2010c038806a891f0004005801105b20a8c0ee80df0906035406c80e3041e08340ef80dd03b60ce418281ef048e05242488249027208fc093811f022e043c11981e9062e123a248c009002a003c003801300220a8c157836106c60cb41e883cd07c20f5c00b8201040a070424481a70516066413f818b030605f40ba816d02ca05740aa814b04a2054c12b81f102b607cc1a28163067e05ac21a8173010605ec048827700fa07fc1ba8460891f00040048015001e001c0098011053e0a8415182af06c20d8c1bf832d07a20f341f083d7002e006c10082050382120c06a80d90912069c145819904fe062c0c1817d02ea05b40b2815d090e0cbc186844500c6022404a8071012202b402b807d00fe020404e84750916056c0b1826102d605cc0bd826f0302062413e81970512069414881ab040e0edc1dd848d0366123c0f8824f04ae07cc19f8391086a10cc232835d038a0de40fe841f056e07da247c001002a003c14f82a107a20f3c247835b03fa0acc20f82b703ee0ec41bb8472891f00040028011053e0a84151832d002e006c0e08439086a07141ab838b083e07f423b82b706ee07da246c009002a0fd420081b105360a5c10583c50411122e00a800f00220abc1e883cd02a6095412781f303e20cfc1c88375068a11b2243c0010016002400a8003001e001c009800500220b6416d829f05420ab415182af06c20d8c1a9835106aa0cb41e883cd07c20f5c00b8019003600340ee81e1040208140e081c30906035406b80d9066612240d3828b033209fc0c5836506ce0da41b5837b067a0be40ff81ef03b609dc06e817b041a05cc071816b042a058c075815b01e2054c0a58249027204c40948121023204440848103090e078c17082e3055607940f68221047e03fc0938105023e043408b8115021e04740838233024a04040f4823d04460cbc222813701e6022404a824701da02440568149049e085c03a807b00fa02740a8825503e208440ac81f303be058412f8345067e05a4230843702e20d340e2835704da07dc21d81fd056e113c15a841f074e00e4213803b006d121e000800b00120054001800f000e004c002801105b60a8c157836106c60d4c1a88355065a0f441e683e107ae005c00d8021005a078410082050382072c24180d101aa03641998489034e0a2c10d80f901fe04140868115023a04940968135048a051c0a7815702be059c0b7817704e6061c13d8195050e068c24381e505ca07b411e823f026e049c123811f0292093c08b815104aa07c4087815904b607cc083823302c2097c08081e902d203ec197844502e20874044809502f209b40768091015a09d410b807900fa02740528189042209f40ef8285068a0cfc2248461086a10dc1c4839b069a0d0419281c506ae080c0fb81f508b207f416182c70572076415a82c5085210b401f80410079121e000800b00120054001800f000e004c002801105b60a7c151836306a20d5419683f508020f8400b81e1040a00bc0e0848301a2035406b80d9054a0ccc2438225020e08d410e810f03d203b408b832f088a085c08f80890422049c04881df025e08fc03c813703da091c16583bd07820b240a482090416095414a829b053a07cc0da8297067e0694224828907120e6c14184210586080a244c009002a0fd4200802f037e06b414c829d04120f1410544878002002c001800f05b20b6c16e835103ba0784080822b0446079c10d82f901d6076c10a80dd01c60832242c0010016000c00782d905b60b741a881dd03c20ce419e81db03ce0374116820d0446038c10d80eb0429120e06d81cf01a5) (q (ReplayFast.packedGroup 6 0xabc1b0836307c20f5c10082050912069c145819904fe062c249848303fe09dc0bd817302d6058c0ad8149049e09540f8834503e51266000800b00120054001800f000e004c16c82db05ba0d841b1835306a20f841eb81dd03c2080410280df01c2084c074848703ce123c0f18219090607fc172849903ca069411082890456065c083827d021e062408b8275023e05e40938171025e05a409b816102b205440a48141048e04e40f78131090a04a408481210232044224dc0010016000c00782d905b60b741a881dd03c2037c070821301d2121c0f3848f03c6086407b8229020a043408a811d024a12540a1813b047a090409b8129024204640888109045a126c0f7833903b6037410680e3042a03ac10d80f9092e08ac09c814102920544248815902f205840b88168893700040058009002a000c00780070026004416c82db05460d841b1837f06a20cb41f083d7002e07740f08201040a070424481a70516066413f818b090e123c0f18495090607fc13b817b02e605ac0b1815b0492091c09c8149092e095410d81f301d60cfc10a80e3041a03740ed8339060a11d421a805700e20172241c0010016002400a8003001e001c009800500220b6416d82dd05420a8c157836106c60dfc1a88355065a0f4c1e6840107c20f5c00b801900420094015800d03ba0784100820501be038410980e90382070c0e5848301aa035c06c83330912121c0f3848f03c6086407b8229020a043408a811d024a1254249837d06e607bc1248139026204a40908119022204241168497043603ac10a80e3041e08340ef80dd03b60c1424d81ed047a08fc09b8127048e047c0a4824f022e07c4087823303d20cbc1868381088a018c044809500e20244056804d009e015402c807500f601f4040809d014a122c0ad816302d605cc0bd8181031209f40cb82890522081c1dd848d086a0c041c5847706ee10ec2278319089a0cdc225845903ae103423c81d1068611ba246c02703a6123224dc0010016002400a8003001e001c009801105b20b6c16e836106c60d4c1a8832d07c20f5c00b81dd03c2080410280df01c2084c07481c10906035406c848703ce123c0f1821905ca12640f281a504420a241158197020e08d413e810f03d2062408b832f061a060408f844502f6049c0448173025e02440b5813700fa058c123815b09160522246c0010016002400a8003001e001c009800500220b6416d82dd055e0d841b1835306a20cb41f083d7002e00b40ee81e10402081406f80e1042603a40e0848301a2035406c8489034e0a2c0cc827f0316060c0be817502da059424381e7091e078c10c80f7045204140868115023a0494249823d047e04dc0938247023e0524127811703e2043c1a2835b06920e5c083823303e608ac0f4825504420cbc186838102b609740f2844502c607d4058816b04c60b0415880bd02e602ec0bd826f030207f40c482b904fa065c14282890406069414882c30356123410381b9037a0eec21282bf057a10ac0fc81d9076611f2249c0010016002400a8003001e001c009800500220b6416d82dd05460d841b1835106aa0cb41e883cd07c20f5c00b802703ba0784100820501be038410980e90382120c06880d501b212240d3828b033209fc0c5818302fa05d40b6816502ba121c0f3848f03c6086407b8229092a054c12b815b04ba07cc0b1816b02e605ec137818104ee06240ff827d06fa0dcc1c88197050a07bc1448249034a0a4409c81ab091a081c09881b9037a0ebc094812102320444084822d092e086c0758215041e077c19f849903da08fc093811f022e043c11981e9076e111c044809100fa11a40e9834b06ba0e640fa81fd04060b0416184928933002400a83f5080200bc1de83c10412082c14e8296892700040058003001e001c00882d905b60b741a98351065a005c010802d03ba078406f80e1042603a40e081cb0906034406a80d90666121c0f3848f03c6086407b8229020e08cc11581e904420edc22381e50112025415c82b1012202b42128079014a0afc224842b0652076422c44978002002c001800f05ba0d4c1aa848703ce03e4111822b03ca041c172810f03da045c11f8127023d1256000800b00120054001800f000e004c00882d905b60b7415182af06c20d8c1a9835106aa0cb41e883cd07c20f5c00b81dd03c2080410280df0382120c06a80d90912069c145819904fe062c0c1817d02ea05b40b2815d02aa053424381e7091e078c0a5825102a6095c0f8815b03e6058c0b5817302f6060413b818903fe09f41be837307220dd40cb81ef0512092c148813b040e04cc1d783b9077604ac23b81230102026c08d8091015a044c04480a7088e11ac0f48345046e077c116820f042a03ac10d80f9044608ac0f2823505ca04440f68119048204a4090448f8002002c00480150006003c0038013000a004416c82db05ba0d841b1835306a20d541f083d703ba0784100820501be038410980e901de120c06a80d701b212240d3828b033209fc0c5848703ce0b8417182ab03ca07b410f8229020a043408a811d024a08f409b848f042a03ac07882210456041c0878117023e049c11f8139028205240a8815902c205a40b88179092a0c5c1b981e903fe08d413b811102f604640b9812102d604a40b1824102b604ec0a9814b0285) (ReplayFast.packedGroup 3 0x2002c001800f05b20b6c16e82a306a20d540ee81e101be121c0f3848f03c612540a1813b093207b41208129024204640888109045a03ec10e80ed042e124c0ef820f0422085410680eb01ba086c0ed8497067204e412481ee8927000c0078355093207b424984890935124e000800b0006003c16c82db05ba0d441aa81dd03c2037c070821301d2121c0f3848f03c6086407b8229020a043408a811d024a12540a1813b093207b411e8241026e04a40908119022204241168141048e04e40f784970672086c0ed80eb01ba0854071820c8913002400a80070026)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x8000002000080001000040001000090000010040000010002000260 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000002000080001000040001000090000010040000010002000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1834f001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x8000000000000000000000000000000080000000000000000000000 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have b60 : plus l z d 60 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 60 = true ↔ (∃ i,(z i).2.val=59 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 59 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b96 : plus l z d 96 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 96 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
  have b38 : plus l z d 38 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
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
      exact peel_all [91,219] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b45,b109]) rfl
    ·
      have b45 : plus l z d 45 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 44 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_45) (eq.mp a))
      exact peel_all [5,6,9,25,40,66,76,100,103,120,138,156,175,193,219] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b33,b38,b50,b51,b60,b69,b78,b87,b96,b109]) rfl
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
          exact peel_all [5,6,9,25,40,66,76,91,100,103,120,138,141,156,175,193,218] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b33,b38,b45,b50,b51,b60,b69,b70,b78,b87,b96,b109]) rfl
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
          exact peel_all [5,6,9,25,40,66,76,91,100,103,120,138,140,156,175,193,218] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b33,b38,b45,b50,b51,b60,b69,b70,b78,b87,b96,b109]) rfl
    ·
      have b45 : plus l z d 45 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 45 = true ↔ (∃ i,(z i).2.val=44 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 44 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_45) (eq.mp a))
      by_cases h_79 : (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1)
      ·
        have b79 : plus l z d 79 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 14 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_79)
        by_cases h_15 : (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1)
        ·
          have b15 : plus l z d 15 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 14 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_15)
          exact peel_all [31,159] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b15,b79]) rfl
        ·
          have b15 : plus l z d 15 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 14 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_15) (eq.mp a))
          exact peel_all [5,6,9,25,40,66,76,90,100,103,120,138,156,159,175,193,218] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b20,b33,b38,b45,b50,b51,b60,b69,b78,b79,b87,b96,b109]) rfl
      ·
        have b79 : plus l z d 79 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 14 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_79) (eq.mp a))
        by_cases h_15 : (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1)
        ·
          have b15 : plus l z d 15 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 14 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_15)
          exact peel_all [5,6,9,25,31,40,66,76,90,100,103,120,138,156,158,175,193,218] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b20,b33,b38,b45,b50,b51,b60,b69,b78,b79,b87,b96,b109]) rfl
        ·
          have b15 : plus l z d 15 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 14 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_15) (eq.mp a))
          exact peel_all [5,6,9,25,30,40,66,76,90,100,103,120,138,156,158,175,193,218] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b20,b33,b38,b45,b50,b51,b60,b69,b78,b79,b87,b96,b109]) rfl
