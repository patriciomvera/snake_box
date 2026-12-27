import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4211067))) (.fork (.fork (leaf 4522433) (leaf 46734412128261)) (.fork (leaf 4440547) (leaf 101716973625397)))) (.fork (.fork (.fork (leaf 39729766433) (leaf 138003676356763)) (.fork (leaf 466329117457) (leaf 4407807))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 16084282273381965851)) (.fork (leaf 56007327) (leaf 136902151184565))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 442166977231))) (.fork (.fork (leaf 57842559) (leaf 130303738880045)) (.fork (leaf 141304224768221) (leaf 70927023824959)))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 52615184480)) (.fork (leaf 42548682827) (leaf 68727329300533))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 107211444477955)) (.fork (leaf 139104396091565) (leaf 86322065858587))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 54516201) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 72018749857795) (leaf 4391253)) (.fork (leaf 138005018271867) (leaf 130303738617901)))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 65427854876711)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4473269)) (.fork (leaf 41206341687) (leaf 114912724033677))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 112706183602189)) (.fork (leaf 141304358904001) (leaf 59930162339885))) (.fork (.fork (leaf 56318661) (leaf 103915996946589)) (.fork (leaf 689) (leaf 113811198713999)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 4588029) (leaf 54225993848))) (.fork (.fork (leaf 55794309) (leaf 43219853397)) (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489677) (.fork (leaf 66528440279127) (leaf 138005018599635))) (.fork (.fork (leaf 106113677893777) (leaf 472101184289)) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 46732801187861) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 137997098901563)) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713))) (.fork (.fork (leaf 4440491) (leaf 139105066770555)) (.fork (leaf 4391291) (leaf 57731273482311)))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 452503003883)) (.fork (leaf 99516876496949) (leaf 601))) (.fork (.fork (leaf 123709890928797) (leaf 911196409186092210184163819568)) (.fork (leaf 4506095) (leaf 467537224469))))) :=
  ⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85218258280467) (.fork (leaf 67627146567755) (leaf 673))) (.fork (.fork (leaf 54139323) (leaf 1143928535577249675705230409806)) (.fork (leaf 4506029) (leaf 4424189)))) (.fork (.fork (.fork (leaf 4538837) (leaf 113812943986823)) (.fork (leaf 455724622579) (leaf 25840603766799))) (.fork (.fork (leaf 42817151055) (leaf 1138971334737397541162416439372)) (.fork (leaf 4506097) (leaf 470893077275))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 107213323526147)) (.fork (leaf 4292893) (leaf 4243787))) (.fork (.fork (leaf 28039358603267) (leaf 141304358510783)) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (.fork (leaf 4260137) (leaf 132505178579145)) (.fork (leaf 58384681) (leaf 97318390046765))) (.fork (.fork (leaf 4374829) (leaf 1158785629363652716748094996564)) (.fork (leaf 119311307448517) (leaf 51809779796))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56630687899719) (.fork (leaf 4588005) (leaf 55450203))) (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 114912723574861) (leaf 57285435)))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 62125695672337)) (.fork (leaf 56367819) (leaf 124801751244899))) (.fork (.fork (leaf 54352341) (leaf 62127843418129)) (.fork (leaf 476933612333) (leaf 106115288719541))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 43756789853) (leaf 94018647187587)) (.fork (leaf 53926305) (leaf 139104664330421))) (.fork (.fork (leaf 123708011454609) (leaf 52228882915343)) (.fork (leaf 4440523) (leaf 4538779)))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 4374827) (leaf 137996964618299)) (.fork (leaf 4342099) (leaf 4424185))))) :=
  ⟨⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384741) (.fork (leaf 841863304062557166928214507540) (leaf 139105067229307))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4571585)) (.fork (leaf 4391269) (leaf 49796268086)))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4506083)) (.fork (leaf 4538769) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 112706183635021))))) :=
  ⟨⟨⟨(endC h 49 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 85216110829595)) (.fork (leaf 15940131898786537499) (leaf 44964896879))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 96210421899303)) (.fork (leaf 4440533) (leaf 66527500754985)))) (.fork (.fork (.fork (leaf 55614063) (leaf 42682916941)) (.fork (leaf 31339772813353) (leaf 140202833862871))) (.fork (.fork (leaf 53565813) (leaf 1138976170883397857448144502860)) (.fork (leaf 4424177) (leaf 57465681))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 16 6 (by decide)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)) (.fork (leaf 130307497500845) (leaf 120407060602907)))) (.fork (.fork (.fork (leaf 56548065) (leaf 4374801)) (.fork (leaf 4489697) (leaf 54663675))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4276601)) (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4243837)) (.fork (leaf 51407077454) (leaf 4473317))) (.fork (.fork (leaf 4473237) (leaf 453979579121)) (.fork (leaf 623) (leaf 121510062301325)))) (.fork (.fork (.fork (leaf 851768033450251791294590943256) (leaf 141304224751841)) (.fork (leaf 62125695672361) (leaf 123709622509781))) (.fork (.fork (leaf 4210971) (leaf 16516610251866202171)) (.fork (leaf 106115691372719) (leaf 42686259806))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 113811198697607) (.fork (leaf 58203051) (leaf 135804653068499))) (.fork (.fork (leaf 457201197817) (leaf 668530540958528860065840054278)) (.fork (leaf 647) (leaf 55528894341157)))) (.fork (.fork (.fork (leaf 4587981) (leaf 69826975162455)) (.fork (leaf 136905641205941) (leaf 57662313))) (.fork (.fork (leaf 4473267) (leaf 575)) (.fork (leaf 4530727) (leaf 140203907735727))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 464852542219)) (.fork (leaf 99515801968661) (leaf 64328477483107))) (.fork (.fork (leaf 48051224604) (leaf 54430859288579)) (.fork (leaf 990414902064898750246514917392) (leaf 4292907)))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 4243795)) (.fork (leaf 1247920940039705221736103870584) (leaf 58384725))) (.fork (.fork (leaf 140204578660475) (leaf 95115071037453)) (.fork (leaf 70926889607261) (leaf 117111747322053))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4972718) (leaf 65424633258023)) (.fork (leaf 139103322218653) (leaf 911196409186092210184164016208)))) (.fork (.fork (.fork (leaf 4571549) (leaf 57105189)) (.fork (leaf 141304358969569) (leaf 85218258542619))) (.fork (.fork (leaf 68727060930605) (leaf 15940171481205268579)) (.fork (leaf 56187573) (leaf 138001260109979))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4325729) (.fork (leaf 45636067449) (leaf 443643552467))) (.fork (.fork (leaf 136905775308983) (leaf 58022805)) (.fork (leaf 4235779) (leaf 4489725)))) (.fork (.fork (.fork (leaf 4211071) (leaf 66527500738601)) (.fork (leaf 53823291506) (leaf 641))) (.fork (.fork (leaf 123709890896077) (leaf 69827109511271)) (.fork (leaf 4588017) (leaf 57613155))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 132503030833297) (leaf 4374813))) (.fork (.fork (leaf 4456905) (leaf 16228415060087103611)) (.fork (leaf 464449839883) (leaf 129207986053219)))) (.fork (.fork (.fork (leaf 448207512287) (leaf 123709085556881)) (.fork (leaf 137997098901619) (leaf 58384693))) (.fork (.fork (leaf 70927023825015) (leaf 52212482138)) (.fork (leaf 56630687948871) (leaf 631))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩,⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(endC h 25 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 437334549187) (leaf 121509793800269)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 4506031) (leaf 4227417)) (.fork (leaf 141303956250817) (leaf 76425118900227)))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504)) (.fork (leaf 132505178595533) (leaf 931005867408065628105368862776))))) :=
  ⟨⟨⟨⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 100617059360903) (.fork (leaf 58399683) (leaf 11545476112387))) (.fork (.fork (leaf 140204578824383) (leaf 747768376060085868192602570766)) (.fork (leaf 655) (leaf 67623924883483)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 53959077)) (.fork (leaf 56628540153895) (leaf 4211023))) (.fork (.fork (leaf 473577759523) (leaf 583)) (.fork (leaf 101716972740661) (leaf 4538827))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 56908557)) (.fork (leaf 4424129) (leaf 46734143692805))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (leaf 58384761)))) (.fork (.fork (.fork (leaf 140204713140347) (leaf 4243835)) (.fork (leaf 4555201) (leaf 55530505150469))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 593) (leaf 4276533))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 4432411) (leaf 70926889525345))) (.fork (.fork (leaf 16079778123998781467) (leaf 665)) (.fork (leaf 141302345244833) (leaf 473846227747)))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 635))) (.fork (.fork (leaf 123710025162959) (leaf 121509793341517)) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57449295) (leaf 106114751783085)) (.fork (leaf 123709622493385) (leaf 69826572574767))) (.fork (.fork (leaf 16516663028425121947) (leaf 132507057627309)) (.fork (leaf 86322065793051) (leaf 56531679)))) (.fork (.fork (.fork (leaf 1104319288879598739917588643902) (leaf 4424161)) (.fork (leaf 54532587) (leaf 72019286728707))) (.fork (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)) (.fork (leaf 56631493189671) (leaf 55401045))))) :=
  ⟨⟨⟨⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522421) (.fork (leaf 615) (leaf 139103053652125))) (.fork (.fork (leaf 114912724033613) (leaf 4309361)) (.fork (leaf 141304358772929) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 58186665) (leaf 4325759))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62129453998121) (leaf 54494462076)) (.fork (leaf 457066963705) (leaf 645))) (.fork (.fork (leaf 53778831) (leaf 29140078370853)) (.fork (leaf 4506061) (leaf 66528440279095)))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 123705863938193) (leaf 57645927))) (.fork (.fork (leaf 40134925950981) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 46732801122309) (leaf 106115691323553)) (.fork (leaf 129208120270947) (leaf 54876693)))) (.fork (.fork (.fork (leaf 4210987) (leaf 132505178546321)) (.fork (leaf 137997233119347) (leaf 48934106603603))) (.fork (.fork (leaf 58384717) (leaf 140204578857083)) (.fork (leaf 4440531) (leaf 70926889607285))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 134705812644067)) (.fork (leaf 98416693764227) (leaf 55253571))) (.fork (.fork (leaf 134702322458677) (leaf 40669405231)) (.fork (leaf 139103322218701) (leaf 965653078595662189055595044870)))) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 4522397)) (.fork (leaf 57088803) (leaf 66526426865737))) (.fork (.fork (leaf 123710025179351) (leaf 67627146567723)) (.fork (leaf 1208304440598833875861399470184) (leaf 56171187))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 45501833335) (leaf 443509318355))) (.fork (.fork (leaf 58006419) (leaf 4555181)) (.fork (leaf 4440573) (leaf 62129454227497)))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 639)) (.fork (leaf 439079592649) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4530727) (leaf 106114751766673)) (.fork (leaf 53332555767885) (leaf 136904298930377))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 5 11 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136904835801289) (leaf 16480616639220310139)) (.fork (leaf 45631544647683) (leaf 46843117578))) (.fork (.fork (leaf 4588001) (leaf 448073278175)) (.fork (leaf 4276521) (leaf 114912724066449)))) (.fork (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412))) (.fork (.fork (leaf 51944013910) (leaf 454248047345)) (.fork (leaf 629) (leaf 67627683438675))))) :=
  ⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 822024830477183337389646970892) (.fork (leaf 141304224555201) (leaf 123709622509769))) (.fork (.fork (leaf 16228362279233740827) (leaf 138004616012003)) (.fork (leaf 461765157637) (leaf 140200686117039)))) (.fork (.fork (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)) (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 62128917192777) (leaf 58383297)) (.fork (leaf 105015105904687) (leaf 140204578889919))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 85214231765019)) (.fork (leaf 136905372803301) (leaf 55958169))) (.fork (.fork (leaf 4210959) (leaf 653)) (.fork (leaf 67624193450011) (leaf 4456927)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 56628003282983) (leaf 134705544077493))) (.fork (.fork (leaf 99513654485013) (leaf 4596271)) (.fork (leaf 52231030431771) (leaf 4571547))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56892171) (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701))) (.fork (.fork (leaf 129207851311203) (leaf 55056939)) (.fork (leaf 137996964552795) (leaf 4391251)))) (.fork (.fork (.fork (leaf 4456953) (leaf 1054795642494563965795006758954)) (.fork (leaf 139105067163771) (leaf 95115071070253))) (.fork (.fork (leaf 4596271) (leaf 61029942616163)) (.fork (leaf 4571537) (leaf 452368769771))))) :=
  ⟨⟨⟨(monoC true 23 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 599) (.fork (leaf 123709890928845) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 4456943) (leaf 53332287332425)) (.fork (leaf 4210991) (leaf 85218258313243)))) (.fork (.fork (.fork (leaf 15935627749403353115) (leaf 56138415)) (.fork (leaf 871577492225609516479488393296) (leaf 671))) (.fork (.fork (leaf 53331750412365) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 34637770743823))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473301) (.fork (leaf 69827243728959) (leaf 57731273269289))) (.fork (.fork (leaf 455590388467) (leaf 5218380)) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196)))) (.fork (.fork (.fork (leaf 4456945) (leaf 470758843163)) (.fork (leaf 106114751766697) (leaf 67626341195803))) (.fork (.fork (leaf 1267728283084220674327277207680) (leaf 4358451)) (.fork (leaf 136903762026697) (leaf 89620063739907))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503)) (.fork (leaf 16476099295160590435) (leaf 139104127393965))) (.fork (.fork (leaf 463241732871) (leaf 125909315919971)) (.fork (leaf 4522465) (leaf 54680061)))) (.fork (.fork (.fork (leaf 4301323) (leaf 58384669)) (.fork (leaf 4407803) (leaf 4268551))) (.fork (.fork (leaf 4211047) (leaf 56630151028807)) (.fork (leaf 4506085) (leaf 4522389))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55433817) (.fork (leaf 24740957888517) (leaf 110510650499207))) (.fork (.fork (leaf 435857973953) (leaf 121510062301261)) (.fork (leaf 4391281) (leaf 57269049)))) (.fork (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 851768033450220264447797690392)) (.fork (leaf 141304224751809) (leaf 4243739))) (.fork (.fork (leaf 16512106102483017787) (leaf 812149115899509319876720771140)) (.fork (leaf 4506089) (leaf 56351433))))) :=
  ⟨⟨⟨(monoC true 15 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 5218911) (leaf 54335955)) (.fork (leaf 4506063) (leaf 62128917192781))) (.fork (.fork (leaf 476799378221) (leaf 141304358985919)) (.fork (leaf 70927023808625) (leaf 136904835915977)))) (.fork (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 85221614641283) (leaf 440690401997))) (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 38655893521) (leaf 114912858317003))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718))) (.fork (.fork (leaf 54431396159491) (leaf 55024167)) (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 58384727) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 125907840344261) (leaf 61029808365607)) (.fork (leaf 452771472107) (leaf 14844413698051))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 42 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 53002939)) (.fork (leaf 121510062301381) (leaf 4227441))) (.fork (.fork (leaf 467805692693) (leaf 141304358969537)) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349)))) (.fork (.fork (.fork (leaf 15935667331822084195) (leaf 460288582399)) (.fork (leaf 138001260044443) (leaf 681))) (.fork (.fork (leaf 62128917192783) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 4235779))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 66524279119913))) (.fork (.fork (leaf 53746059) (leaf 54428711542787)) (.fork (leaf 4424141) (leaf 138005152948451)))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 4555265)) (.fork (leaf 4473289) (leaf 16223910910703919227))) (.fork (.fork (leaf 56711925) (leaf 47245819920)) (.fork (leaf 133606032564323) (leaf 4374825))))) :=
  ⟨⟨⟨(monoC true 17 5 (by decide)),⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 137997098901611)) (.fork (leaf 58384695) (leaf 141304224768245))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)) (.fork (leaf 4440517) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 42414448713) (leaf 66528306044981)) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 141303956119745) (leaf 757673105447744466510940487698)) (.fork (leaf 136903762043081) (leaf 80823165411331))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129856897103) (.fork (leaf 16512158879041675419) (leaf 138004481728683))) (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (leaf 133)))) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)) (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 478410187567) (leaf 37933755179011)) (.fork (leaf 131403384971311) (leaf 140204578693311))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 85216110813211)) (.fork (leaf 16084264681195659291) (leaf 136904835899593))) (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 44025258081) (leaf 112711552966797)))) (.fork (.fork (.fork (leaf 442032743119) (leaf 57826173)) (.fork (leaf 134702322573365) (leaf 134702322065461))) (.fork (.fork (leaf 121506840682651) (leaf 466194883345)) (.fork (leaf 4456897) (leaf 4243813))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 7 14 4 (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55530236715013) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))) (.fork (.fork (leaf 451160662759) (leaf 139105066262651)) (.fork (leaf 4522489) (leaf 58384765)))) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1228113899115955198964373520496)) (.fork (leaf 470624609051) (leaf 97318524526737))) (.fork (.fork (leaf 4276531) (leaf 136904298930389)) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 16512158879041937563) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 102814874558491))) (.fork (.fork (leaf 4456929) (leaf 72020360470531)) (.fork (leaf 138004481400955) (leaf 4243757)))) (.fork (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 886434585716887172541300916262)) (.fork (leaf 4440549) (leaf 55417431))) (.fork (.fork (leaf 4555189) (leaf 41743278143)) (.fork (leaf 53188935) (leaf 53328528777233))))) :=
  ⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 57252663) (leaf 141304224751857))) (.fork (.fork (leaf 26941055115281) (leaf 120406925860891)) (.fork (leaf 16512123694669062235) (leaf 4456937)))) (.fork (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 43354087511) (leaf 440556167885))) (.fork (.fork (leaf 29140078338053) (leaf 4538829)) (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 472235418401)) (.fork (leaf 4440499) (leaf 51132995575837))) (.fork (.fork (leaf 38521659407) (leaf 99513654517813)) (.fork (leaf 1134023806189564056888371396682) (leaf 112705109844037))))) :=
  ⟨⟨⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 47782756376) (leaf 133606166782051))) (.fork (.fork (leaf 54893079) (leaf 137997233119339)) (.fork (leaf 4211027) (leaf 58384719)))) (.fork (.fork (.fork (leaf 4506027) (leaf 4243797)) (.fork (leaf 140204578791547) (leaf 4473299))) (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 50467438656) (leaf 128108474425541))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),⟨(carry (missingC h 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 452637237995)) (.fork (leaf 134702322327605) (leaf 69825498701903))) (.fork (.fork (leaf 4972590) (leaf 123709890863261)) (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (leaf 4538781) (leaf 467671458581)) (.fork (leaf 131404458745903) (leaf 141304358969585))) (.fork (.fork (leaf 26941189365801) (leaf 136905775325399)) (.fork (leaf 62129722662957) (leaf 460154348287))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 96216999387271))) (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (.fork (leaf 62127843434569) (leaf 4571565)))) (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4465183)) (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927))) (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 132504104607917)) (.fork (leaf 16476112489837125755) (leaf 56695539))) (.fork (.fork (leaf 4456895) (leaf 127008962797667)) (.fork (leaf 54712833) (leaf 4309289)))) (.fork (.fork (.fork (leaf 132506252353741) (leaf 137997233135739)) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))) (.fork (.fork (leaf 42280214599) (leaf 67627683438643)) (.fork (leaf 136904298930391) (leaf 16223858129850556443))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 123709085573325) (leaf 931005867666333557035696324664)) (.fork (leaf 4456951) (leaf 478275953455)))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 119311441666247)) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 43891023967) (leaf 67623924949019)) (.fork (leaf 95118293082253) (leaf 441898509007))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57809787) (leaf 39058595863)) (.fork (leaf 762606125262424593148619816980) (leaf 78624276406403))) (.fork (.fork (leaf 4506059) (leaf 88521223397525)) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 137996964552763))) (.fork (.fork (leaf 4473337) (leaf 58384753)) (.fork (leaf 4407723) (leaf 139105067032699))))) :=
  ⟨⟨⟨⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 40266702889) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 4440477)) (.fork (leaf 57072417) (leaf 66526963769429))) (.fork (.fork (leaf 70926621089889) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 443375084243))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62127843434573) (leaf 140204444672215)) (.fork (leaf 4489633) (leaf 57990033))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 53286355050) (leaf 55630449)) (.fork (leaf 140202833862863) (leaf 438945358537))) (.fork (.fork (leaf 4489713) (leaf 67626072694811)) (.fork (leaf 127008827564131) (leaf 4538849))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel)),(incC true 5 11 3 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 447939044063) (.fork (leaf 4227369) (leaf 123709085556937))) (.fork (.fork (leaf 4325753) (leaf 4440571)) (.fork (leaf 4555237) (leaf 4538773)))) (.fork (.fork (.fork (leaf 454113813233) (leaf 42334217674757)) (.fork (leaf 767577834835439091427274276902) (leaf 130306155323469))) (.fork (.fork (leaf 67627817787491) (leaf 141304224686305)) (.fork (leaf 136903762043093) (leaf 461630923525))))) :=
  ⟨⟨⟨(incC true 11 22 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 15 31 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 70927023808609))) (.fork (.fork (leaf 457335431929) (leaf 4571575)) (.fork (leaf 649) (leaf 85221748859011)))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 827006209981051255601953849414)) (.fork (leaf 139104664461493) (leaf 577))) (.fork (.fork (leaf 141303956119769) (leaf 4563499)) (.fork (leaf 4407755) (leaf 112706183602251))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 64328745918563) (leaf 46734412161093)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 58384737) (leaf 138005018534011))) (.fork (.fork (leaf 97318389293101) (leaf 125908377215173)) (.fork (leaf 65427854876743) (leaf 117110136348821))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 23 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 121510330736797)) (.fork (leaf 4505991) (leaf 4260209))) (.fork (.fork (leaf 112707257475149) (leaf 141304358904033)) (.fork (leaf 62125695688749) (leaf 86322064891931)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 46173003905) (leaf 69823216607263))) (.fork (.fork (leaf 443777786579) (leaf 124806046703747)) (.fork (leaf 58039191) (leaf 4268551))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555261) (.fork (leaf 66528037642313) (leaf 643))) (.fork (.fork (leaf 53762445) (leaf 54429248413699)) (.fork (leaf 4440525) (leaf 138005287166179)))) (.fork (.fork (.fork (leaf 57629541) (leaf 53332555702301)) (.fork (leaf 4465183) (leaf 18144022454287))) (.fork (.fork (leaf 4506057) (leaf 464584073995)) (.fork (leaf 29139004465157) (leaf 47380054034))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 737863646672391243276268879882) (leaf 132506252353737))) (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 633)) (.fork (leaf 437468783299) (leaf 112713163448397))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4276569))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141303419248833) (.fork (leaf 99517815234611) (leaf 89619258433539))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)) (.fork (leaf 132507057823917) (leaf 56515293)))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 7129))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 70926889590881)) (.fork (leaf 85218258296859) (leaf 16079760531812474907))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 657) (leaf 4587999)) (.fork (leaf 53975463) (leaf 1030033818471898054197563752480))) (.fork (.fork (leaf 473711993635) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 1223157303181730225354450518126)))) (.fork (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4555257))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4211067))) (.fork (.fork (leaf 4522433) (leaf 46734412128261)) (.fork (leaf 4440547) (leaf 101716973625397)))) (.fork (.fork (.fork (leaf 39729766433) (leaf 138003676356763)) (.fork (leaf 466329117457) (leaf 4407807))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 16084282273381965851)) (.fork (leaf 56007327) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 442166977231))) (.fork (.fork (leaf 57842559) (leaf 130303738880045)) (.fork (leaf 141304224768221) (leaf 70927023824959)))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 52615184480)) (.fork (leaf 42548682827) (leaf 68727329300533))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 107211444477955)) (.fork (leaf 139104396091565) (leaf 86322065858587)))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 54516201) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 72018749857795) (leaf 4391253)) (.fork (leaf 138005018271867) (leaf 130303738617901)))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 65427854876711)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 4473269)) (.fork (leaf 41206341687) (leaf 114912724033677))))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 112706183602189)) (.fork (leaf 141304358904001) (leaf 59930162339885))) (.fork (.fork (leaf 56318661) (leaf 103915996946589)) (.fork (leaf 689) (leaf 113811198713999)))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 475457037097)) (.fork (leaf 4588029) (leaf 54225993848))) (.fork (.fork (leaf 55794309) (leaf 43219853397)) (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489677) (.fork (leaf 66528440279127) (leaf 138005018599635))) (.fork (.fork (leaf 106113677893777) (leaf 472101184289)) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065)))) (.fork (.fork (.fork (leaf 34636831121435) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 46732801187861) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307))))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (leaf 137997098901563)) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713))) (.fork (.fork (leaf 4440491) (leaf 139105066770555)) (.fork (leaf 4391291) (leaf 57731273482311)))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 452503003883)) (.fork (leaf 99516876496949) (leaf 601))) (.fork (.fork (leaf 123709890928797) (leaf 911196409186092210184163819568)) (.fork (leaf 4506095) (leaf 467537224469)))))) (.fork (.fork (.fork (.fork (leaf 85218258280467) (.fork (leaf 67627146567755) (leaf 673))) (.fork (.fork (leaf 54139323) (leaf 1143928535577249675705230409806)) (.fork (leaf 4506029) (leaf 4424189)))) (.fork (.fork (.fork (leaf 4538837) (leaf 113812943986823)) (.fork (leaf 455724622579) (leaf 25840603766799))) (.fork (.fork (leaf 42817151055) (leaf 1138971334737397541162416439372)) (.fork (leaf 4506097) (leaf 470893077275))))) (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 107213323526147)) (.fork (leaf 4292893) (leaf 4243787))) (.fork (.fork (leaf 28039358603267) (leaf 141304358510783)) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (.fork (leaf 4260137) (leaf 132505178579145)) (.fork (leaf 58384681) (leaf 97318390046765))) (.fork (.fork (leaf 4374829) (leaf 1158785629363652716748094996564)) (.fork (leaf 119311307448517) (leaf 51809779796)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630687899719) (.fork (leaf 4588005) (leaf 55450203))) (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 114912723574861) (leaf 57285435)))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 62125695672337)) (.fork (leaf 56367819) (leaf 124801751244899))) (.fork (.fork (leaf 54352341) (leaf 62127843418129)) (.fork (leaf 476933612333) (leaf 106115288719541))))) (.fork (.fork (.fork (.fork (leaf 43756789853) (leaf 94018647187587)) (.fork (leaf 53926305) (leaf 139104664330421))) (.fork (.fork (leaf 123708011454609) (leaf 52228882915343)) (.fork (leaf 4440523) (leaf 4538779)))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 4374827) (leaf 137996964618299)) (.fork (leaf 4342099) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 58384741) (.fork (leaf 841863304062557166928214507540) (leaf 139105067229307))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4571585)) (.fork (leaf 4391269) (leaf 49796268086)))) (.fork (.fork (.fork (leaf 55531042021381) (leaf 4506083)) (.fork (leaf 4538769) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 112706183635021))))) (.fork (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 85216110829595)) (.fork (leaf 15940131898786537499) (leaf 44964896879))) (.fork (.fork (leaf 846815668756404478286534066198) (leaf 96210421899303)) (.fork (leaf 4440533) (leaf 66527500754985)))) (.fork (.fork (.fork (leaf 55614063) (leaf 42682916941)) (.fork (leaf 31339772813353) (leaf 140202833862871))) (.fork (.fork (leaf 53565813) (leaf 1138976170883397857448144502860)) (.fork (leaf 4424177) (leaf 57465681))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)) (.fork (leaf 130307497500845) (leaf 120407060602907)))) (.fork (.fork (.fork (leaf 56548065) (leaf 4374801)) (.fork (leaf 4489697) (leaf 54663675))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 4276601)) (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4243837)) (.fork (leaf 51407077454) (leaf 4473317))) (.fork (.fork (leaf 4473237) (leaf 453979579121)) (.fork (leaf 623) (leaf 121510062301325)))) (.fork (.fork (.fork (leaf 851768033450251791294590943256) (leaf 141304224751841)) (.fork (leaf 62125695672361) (leaf 123709622509781))) (.fork (.fork (leaf 4210971) (leaf 16516610251866202171)) (.fork (leaf 106115691372719) (leaf 42686259806)))))) (.fork (.fork (.fork (.fork (leaf 113811198697607) (.fork (leaf 58203051) (leaf 135804653068499))) (.fork (.fork (leaf 457201197817) (leaf 668530540958528860065840054278)) (.fork (leaf 647) (leaf 55528894341157)))) (.fork (.fork (.fork (leaf 4587981) (leaf 69826975162455)) (.fork (leaf 136905641205941) (leaf 57662313))) (.fork (.fork (leaf 4473267) (leaf 575)) (.fork (leaf 4530727) (leaf 140203907735727))))) (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 464852542219)) (.fork (leaf 99515801968661) (leaf 64328477483107))) (.fork (.fork (leaf 48051224604) (leaf 54430859288579)) (.fork (leaf 990414902064898750246514917392) (leaf 4292907)))) (.fork (.fork (.fork (leaf 137997233119323) (leaf 4243795)) (.fork (leaf 1247920940039705221736103870584) (leaf 58384725))) (.fork (.fork (leaf 140204578660475) (leaf 95115071037453)) (.fork (leaf 70926889607261) (leaf 117111747322053))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (.fork (leaf 50601672770) (leaf 1079557465668652625655670014100))) (.fork (.fork (leaf 4972718) (leaf 65424633258023)) (.fork (leaf 139103322218653) (leaf 911196409186092210184164016208)))) (.fork (.fork (.fork (leaf 4571549) (leaf 57105189)) (.fork (leaf 141304358969569) (leaf 85218258542619))) (.fork (.fork (leaf 68727060930605) (leaf 15940171481205268579)) (.fork (leaf 56187573) (leaf 138001260109979))))) (.fork (.fork (.fork (leaf 4325729) (.fork (leaf 45636067449) (leaf 443643552467))) (.fork (.fork (leaf 136905775308983) (leaf 58022805)) (.fork (leaf 4235779) (leaf 4489725)))) (.fork (.fork (.fork (leaf 4211071) (leaf 66527500738601)) (.fork (leaf 53823291506) (leaf 641))) (.fork (.fork (leaf 123709890896077) (leaf 69827109511271)) (.fork (leaf 4588017) (leaf 57613155)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (.fork (leaf 132503030833297) (leaf 4374813))) (.fork (.fork (leaf 4456905) (leaf 16228415060087103611)) (.fork (leaf 464449839883) (leaf 129207986053219)))) (.fork (.fork (.fork (leaf 448207512287) (leaf 123709085556881)) (.fork (leaf 137997098901619) (leaf 58384693))) (.fork (.fork (leaf 70927023825015) (leaf 52212482138)) (.fork (leaf 56630687948871) (leaf 631))))) (.fork (.fork (.fork (.fork (leaf 437334549187) (leaf 121509793800269)) (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 4506031) (leaf 4227417)) (.fork (leaf 141303956250817) (leaf 76425118900227)))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 69826572574823)) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504)) (.fork (leaf 132505178595533) (leaf 931005867408065628105368862776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100617059360903) (.fork (leaf 58399683) (leaf 11545476112387))) (.fork (.fork (leaf 140204578824383) (leaf 747768376060085868192602570766)) (.fork (leaf 655) (leaf 67623924883483)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 53959077)) (.fork (leaf 56628540153895) (leaf 4211023))) (.fork (.fork (leaf 473577759523) (leaf 583)) (.fork (leaf 101716972740661) (leaf 4538827))))) (.fork (.fork (.fork (.fork (leaf 1223161534422098876556561989742) (leaf 56908557)) (.fork (leaf 4424129) (leaf 46734143692805))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (leaf 58384761)))) (.fork (.fork (.fork (leaf 140204713140347) (leaf 4243835)) (.fork (leaf 4555201) (leaf 55530505150469))) (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 593) (leaf 4276533)))))) (.fork (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 4432411) (leaf 70926889525345))) (.fork (.fork (leaf 16079778123998781467) (leaf 665)) (.fork (leaf 141302345244833) (leaf 473846227747)))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 635))) (.fork (.fork (leaf 123710025162959) (leaf 121509793341517)) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352))))) (.fork (.fork (.fork (.fork (leaf 57449295) (leaf 106114751783085)) (.fork (leaf 123709622493385) (leaf 69826572574767))) (.fork (.fork (leaf 16516663028425121947) (leaf 132507057627309)) (.fork (leaf 86322065793051) (leaf 56531679)))) (.fork (.fork (.fork (leaf 1104319288879598739917588643902) (leaf 4424161)) (.fork (leaf 54532587) (leaf 72019286728707))) (.fork (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068)) (.fork (leaf 56631493189671) (leaf 55401045)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522421) (.fork (leaf 615) (leaf 139103053652125))) (.fork (.fork (leaf 114912724033613) (leaf 4309361)) (.fork (leaf 141304358772929) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 58186665) (leaf 4325759))))) (.fork (.fork (.fork (.fork (leaf 62129453998121) (leaf 54494462076)) (.fork (leaf 457066963705) (leaf 645))) (.fork (.fork (leaf 53778831) (leaf 29140078370853)) (.fork (leaf 4506061) (leaf 66528440279095)))) (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603)) (.fork (leaf 123705863938193) (leaf 57645927))) (.fork (.fork (leaf 40134925950981) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173)))))) (.fork (.fork (.fork (.fork (leaf 4587977) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107))) (.fork (.fork (leaf 46732801122309) (leaf 106115691323553)) (.fork (leaf 129208120270947) (leaf 54876693)))) (.fork (.fork (.fork (leaf 4210987) (leaf 132505178546321)) (.fork (leaf 137997233119347) (leaf 48934106603603))) (.fork (.fork (leaf 58384717) (leaf 140204578857083)) (.fork (leaf 4440531) (leaf 70926889607285))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 134705812644067)) (.fork (leaf 98416693764227) (leaf 55253571))) (.fork (.fork (leaf 134702322458677) (leaf 40669405231)) (.fork (leaf 139103322218701) (leaf 965653078595662189055595044870)))) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 4522397)) (.fork (leaf 57088803) (leaf 66526426865737))) (.fork (.fork (leaf 123710025179351) (leaf 67627146567723)) (.fork (leaf 1208304440598833875861399470184) (leaf 56171187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 45501833335) (leaf 443509318355))) (.fork (.fork (leaf 58006419) (leaf 4555181)) (.fork (leaf 4440573) (leaf 62129454227497)))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 639)) (.fork (leaf 439079592649) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4530727) (leaf 106114751766673)) (.fork (leaf 53332555767885) (leaf 136904298930377))))) (.fork (.fork (.fork (.fork (leaf 136904835801289) (leaf 16480616639220310139)) (.fork (leaf 45631544647683) (leaf 46843117578))) (.fork (.fork (leaf 4588001) (leaf 448073278175)) (.fork (leaf 4276521) (leaf 114912724066449)))) (.fork (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412))) (.fork (.fork (leaf 51944013910) (leaf 454248047345)) (.fork (leaf 629) (leaf 67627683438675)))))) (.fork (.fork (.fork (.fork (leaf 822024830477183337389646970892) (.fork (leaf 141304224555201) (leaf 123709622509769))) (.fork (.fork (leaf 16228362279233740827) (leaf 138004616012003)) (.fork (leaf 461765157637) (leaf 140200686117039)))) (.fork (.fork (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)) (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888))) (.fork (.fork (leaf 62128917192777) (leaf 58383297)) (.fork (leaf 105015105904687) (leaf 140204578889919))))) (.fork (.fork (.fork (.fork (leaf 70927023743073) (leaf 85214231765019)) (.fork (leaf 136905372803301) (leaf 55958169))) (.fork (.fork (leaf 4210959) (leaf 653)) (.fork (leaf 67624193450011) (leaf 4456927)))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 56628003282983) (leaf 134705544077493))) (.fork (.fork (leaf 99513654485013) (leaf 4596271)) (.fork (leaf 52231030431771) (leaf 4571547)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56892171) (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701))) (.fork (.fork (leaf 129207851311203) (leaf 55056939)) (.fork (leaf 137996964552795) (leaf 4391251)))) (.fork (.fork (.fork (leaf 4456953) (leaf 1054795642494563965795006758954)) (.fork (leaf 139105067163771) (leaf 95115071070253))) (.fork (.fork (leaf 4596271) (leaf 61029942616163)) (.fork (leaf 4571537) (leaf 452368769771))))) (.fork (.fork (.fork (leaf 599) (.fork (leaf 123709890928845) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 4456943) (leaf 53332287332425)) (.fork (leaf 4210991) (leaf 85218258313243)))) (.fork (.fork (.fork (leaf 15935627749403353115) (leaf 56138415)) (.fork (leaf 871577492225609516479488393296) (leaf 671))) (.fork (.fork (leaf 53331750412365) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 34637770743823)))))) (.fork (.fork (.fork (.fork (leaf 4473301) (.fork (leaf 69827243728959) (leaf 57731273269289))) (.fork (.fork (leaf 455590388467) (leaf 5218380)) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196)))) (.fork (.fork (.fork (leaf 4456945) (leaf 470758843163)) (.fork (leaf 106114751766697) (leaf 67626341195803))) (.fork (.fork (leaf 1267728283084220674327277207680) (leaf 4358451)) (.fork (leaf 136903762026697) (leaf 89620063739907))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503)) (.fork (leaf 16476099295160590435) (leaf 139104127393965))) (.fork (.fork (leaf 463241732871) (leaf 125909315919971)) (.fork (leaf 4522465) (leaf 54680061)))) (.fork (.fork (.fork (leaf 4301323) (leaf 58384669)) (.fork (leaf 4407803) (leaf 4268551))) (.fork (.fork (leaf 4211047) (leaf 56630151028807)) (.fork (leaf 4506085) (leaf 4522389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55433817) (.fork (leaf 24740957888517) (leaf 110510650499207))) (.fork (.fork (leaf 435857973953) (leaf 121510062301261)) (.fork (leaf 4391281) (leaf 57269049)))) (.fork (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 851768033450220264447797690392)) (.fork (leaf 141304224751809) (leaf 4243739))) (.fork (.fork (leaf 16512106102483017787) (leaf 812149115899509319876720771140)) (.fork (leaf 4506089) (leaf 56351433))))) (.fork (.fork (.fork (.fork (leaf 5218911) (leaf 54335955)) (.fork (leaf 4506063) (leaf 62128917192781))) (.fork (.fork (leaf 476799378221) (leaf 141304358985919)) (.fork (leaf 70927023808625) (leaf 136904835915977)))) (.fork (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 85221614641283) (leaf 440690401997))) (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 38655893521) (leaf 114912858317003)))))) (.fork (.fork (.fork (.fork (leaf 132507191861423) (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718))) (.fork (.fork (leaf 54431396159491) (leaf 55024167)) (.fork (leaf 137997233119291) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 58384727) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 125907840344261) (leaf 61029808365607)) (.fork (leaf 452771472107) (leaf 14844413698051))))) (.fork (.fork (.fork (.fork (leaf 69825498701855) (leaf 53002939)) (.fork (leaf 121510062301381) (leaf 4227441))) (.fork (.fork (leaf 467805692693) (leaf 141304358969537)) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349)))) (.fork (.fork (.fork (leaf 15935667331822084195) (leaf 460288582399)) (.fork (leaf 138001260044443) (leaf 681))) (.fork (.fork (leaf 62128917192783) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 4235779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 66524279119913))) (.fork (.fork (leaf 53746059) (leaf 54428711542787)) (.fork (leaf 4424141) (leaf 138005152948451)))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 4555265)) (.fork (leaf 4473289) (leaf 16223910910703919227))) (.fork (.fork (leaf 56711925) (leaf 47245819920)) (.fork (leaf 133606032564323) (leaf 4374825))))) (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 137997098901611)) (.fork (leaf 58384695) (leaf 141304224768245))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 70927023825007)) (.fork (leaf 4440517) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 42414448713) (leaf 66528306044981)) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 141303956119745) (leaf 757673105447744466510940487698)) (.fork (leaf 136903762043081) (leaf 80823165411331)))))) (.fork (.fork (.fork (.fork (leaf 62129856897103) (.fork (leaf 16512158879041675419) (leaf 138004481728683))) (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (leaf 133)))) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)) (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 478410187567) (leaf 37933755179011)) (.fork (leaf 131403384971311) (leaf 140204578693311))))) (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 85216110813211)) (.fork (leaf 16084264681195659291) (leaf 136904835899593))) (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 44025258081) (leaf 112711552966797)))) (.fork (.fork (.fork (leaf 442032743119) (leaf 57826173)) (.fork (leaf 134702322573365) (leaf 134702322065461))) (.fork (.fork (leaf 121506840682651) (leaf 466194883345)) (.fork (leaf 4456897) (leaf 4243813))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55530236715013) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))) (.fork (.fork (leaf 451160662759) (leaf 139105066262651)) (.fork (leaf 4522489) (leaf 58384765)))) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1228113899115955198964373520496)) (.fork (leaf 470624609051) (leaf 97318524526737))) (.fork (.fork (leaf 4276531) (leaf 136904298930389)) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (.fork (leaf 16512158879041937563) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 102814874558491))) (.fork (.fork (leaf 4456929) (leaf 72020360470531)) (.fork (leaf 138004481400955) (leaf 4243757)))) (.fork (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 886434585716887172541300916262)) (.fork (leaf 4440549) (leaf 55417431))) (.fork (.fork (leaf 4555189) (leaf 41743278143)) (.fork (leaf 53188935) (leaf 53328528777233)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 57252663) (leaf 141304224751857))) (.fork (.fork (leaf 26941055115281) (leaf 120406925860891)) (.fork (leaf 16512123694669062235) (leaf 4456937)))) (.fork (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109))))) (.fork (.fork (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 43354087511) (leaf 440556167885))) (.fork (.fork (leaf 29140078338053) (leaf 4538829)) (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 472235418401)) (.fork (leaf 4440499) (leaf 51132995575837))) (.fork (.fork (leaf 38521659407) (leaf 99513654517813)) (.fork (leaf 1134023806189564056888371396682) (leaf 112705109844037))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 47782756376) (leaf 133606166782051))) (.fork (.fork (leaf 54893079) (leaf 137997233119339)) (.fork (leaf 4211027) (leaf 58384719)))) (.fork (.fork (.fork (leaf 4506027) (leaf 4243797)) (.fork (leaf 140204578791547) (leaf 4473299))) (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 50467438656) (leaf 128108474425541))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 452637237995)) (.fork (leaf 134702322327605) (leaf 69825498701903))) (.fork (.fork (leaf 4972590) (leaf 123709890863261)) (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176)))) (.fork (.fork (.fork (leaf 4538781) (leaf 467671458581)) (.fork (leaf 131404458745903) (leaf 141304358969585))) (.fork (.fork (leaf 26941189365801) (leaf 136905775325399)) (.fork (leaf 62129722662957) (leaf 460154348287)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 96216999387271))) (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (.fork (leaf 62127843434569) (leaf 4571565)))) (.fork (.fork (.fork (leaf 846815668756404478836625522758) (leaf 4465183)) (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927))) (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012))))) (.fork (.fork (.fork (.fork (leaf 4555249) (leaf 132504104607917)) (.fork (leaf 16476112489837125755) (leaf 56695539))) (.fork (.fork (leaf 4456895) (leaf 127008962797667)) (.fork (leaf 54712833) (leaf 4309289)))) (.fork (.fork (.fork (leaf 132506252353741) (leaf 137997233135739)) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))) (.fork (.fork (leaf 42280214599) (leaf 67627683438643)) (.fork (leaf 136904298930391) (leaf 16223858129850556443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 123709085573325) (leaf 931005867666333557035696324664)) (.fork (leaf 4456951) (leaf 478275953455)))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 119311441666247)) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 43891023967) (leaf 67623924949019)) (.fork (leaf 95118293082253) (leaf 441898509007))))) (.fork (.fork (.fork (.fork (leaf 57809787) (leaf 39058595863)) (.fork (leaf 762606125262424593148619816980) (leaf 78624276406403))) (.fork (.fork (leaf 4506059) (leaf 88521223397525)) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 137996964552763))) (.fork (.fork (leaf 4473337) (leaf 58384753)) (.fork (leaf 4407723) (leaf 139105067032699)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 40266702889) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (leaf 4440477)) (.fork (leaf 57072417) (leaf 66526963769429))) (.fork (.fork (leaf 70926621089889) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 443375084243))))) (.fork (.fork (.fork (.fork (leaf 62127843434573) (leaf 140204444672215)) (.fork (leaf 4489633) (leaf 57990033))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 53286355050) (leaf 55630449)) (.fork (leaf 140202833862863) (leaf 438945358537))) (.fork (.fork (leaf 4489713) (leaf 67626072694811)) (.fork (leaf 127008827564131) (leaf 4538849)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 447939044063) (.fork (leaf 4227369) (leaf 123709085556937))) (.fork (.fork (leaf 4325753) (leaf 4440571)) (.fork (leaf 4555237) (leaf 4538773)))) (.fork (.fork (.fork (leaf 454113813233) (leaf 42334217674757)) (.fork (leaf 767577834835439091427274276902) (leaf 130306155323469))) (.fork (.fork (leaf 67627817787491) (leaf 141304224686305)) (.fork (leaf 136903762043093) (leaf 461630923525))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 58219437)) (.fork (leaf 140204578889967) (leaf 70927023808609))) (.fork (.fork (leaf 457335431929) (leaf 4571575)) (.fork (leaf 649) (leaf 85221748859011)))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 827006209981051255601953849414)) (.fork (leaf 139104664461493) (leaf 577))) (.fork (.fork (leaf 141303956119769) (leaf 4563499)) (.fork (leaf 4407755) (leaf 112706183602251)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (.fork (leaf 56875785) (leaf 1109271653573455062323789299776))) (.fork (.fork (leaf 64328745918563) (leaf 46734412161093)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 58384737) (leaf 138005018534011))) (.fork (.fork (leaf 97318389293101) (leaf 125908377215173)) (.fork (leaf 65427854876743) (leaf 117110136348821))))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 121510330736797)) (.fork (leaf 4505991) (leaf 4260209))) (.fork (.fork (leaf 112707257475149) (leaf 141304358904033)) (.fork (leaf 62125695688749) (leaf 86322064891931)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 46173003905) (leaf 69823216607263))) (.fork (.fork (leaf 443777786579) (leaf 124806046703747)) (.fork (leaf 58039191) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555261) (.fork (leaf 66528037642313) (leaf 643))) (.fork (.fork (leaf 53762445) (leaf 54429248413699)) (.fork (leaf 4440525) (leaf 138005287166179)))) (.fork (.fork (.fork (leaf 57629541) (leaf 53332555702301)) (.fork (leaf 4465183) (leaf 18144022454287))) (.fork (.fork (leaf 4506057) (leaf 464584073995)) (.fork (leaf 29139004465157) (leaf 47380054034))))) (.fork (.fork (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 737863646672391243276268879882) (leaf 132506252353737))) (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 633)) (.fork (leaf 437468783299) (leaf 112713163448397))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4276569)))))) (.fork (.fork (.fork (.fork (leaf 141303419248833) (.fork (leaf 99517815234611) (leaf 89619258433539))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)) (.fork (leaf 132507057823917) (leaf 56515293)))) (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 7129))) (.fork (.fork (leaf 1262776220732490710621275799678) (leaf 70926889590881)) (.fork (leaf 85218258296859) (leaf 16079760531812474907))))) (.fork (.fork (.fork (.fork (leaf 657) (leaf 4587999)) (.fork (leaf 53975463) (leaf 1030033818471898054197563752480))) (.fork (.fork (leaf 473711993635) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 1223157303181730225354450518126)))) (.fork (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (.fork (leaf 95115071037483) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4555257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973958,984185451737702101558333458,120139825651574157971476,984185451792022408108281878,120139825651606370488344,868114404279976009485094939,15575365796859936,127596536662731886639,3961659608259595000986059673649,127596536630518583352,116292382422731106390073,8451416384296620163979120700,8451416384296690532723298390,559878120757257931113495510918467702,126803903128046243968,8212023098997335974059544713,4001278522268382470115626193034,4476666848432088471460022194315,36775956620,38386765965,38923702414,40534511759,43219194000,44830003345,45366939794,49125494931,51273240724,52884050069,53420986518,53957922967,54494859416,55568732313,56105668762,56642605211,57179541660,57716478109,58253414558,59327287455,59864223904,60401160353,62548906146,64159715491,64696651940,66307461285,66844397734,68992143527,170744811688,7906480082940103114029633705,7933077041267435314578821290,7959673704446862335775183019,1895449268396,1901354979501,1907260625070,8451390126077147916300030146,127989809984170758340,70363060031578063471875343061198,15624128417435870,15575371702440159,1038482444534174224814306,8507328170868614942659023101,8451416384314775299976958216,303476245283290184458277167,7986183889217800907299852595,65443329056519850101964758159671,1761687081272,146848911673,120540664123,1439801270833192475938840372119165069064391943890276675,146312696132,170726461765,150605435206,123761889608,148996395337,145238757706,133428187468,146312433997,149531693390,121467850038112489808,4375833734931270198132414435167456825683,118260847290719539541,103009051139467647226198,121467608145554379100,121503834853592469854,244597424051107799771622916636940865900,252573684006177816238196290913606439296,8153984033592630577723019651,4482700129461215894136961126892461298053,89161234958923429303961611988374793111188594626956,567244319581955947308330195986780582,2472506591164653256699623586803573708080684153803225,265865153430275555696232120871325012464,148461097457,146850484722,91719977986751634469926901208583196203020626432505,145775432186,3288350601024558694781352308517588103727167775735587844152112846942209826144983193864999423]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 289783408040774738432184873796332795363405498658081292519785975987073751860027781752178045320248946914444440695831696480761685407444195482946711207220423884391980553322292952294056333062441324056826475447846317551090663006038941696849280753488384671054233891982142352860115975627070066527268860567912867132638403845441187310201523866537286711066111207433036809113095345167805871449642824553284750494595072043291533053136871941778213236067982276727726424288535080070507636891978585502803173048864566372298599422736476016019850765254153620318700733606446595085134542045580829558287907612058233483359085852637132388212250636878718225352122185421097052502342659711033874447553307488284817955231449295301046298339524205423993584813143217410718927793959448479570758185576102552796008867382231810907846630994276085415056031258981667648892522759961442177390874343151910685908586641740346199281919155939347057191862930359392892630249761925772343423071704646341126559593097247558355148196867489366085624773791262474327755843152598292698964435181861621568390779374126362380420710867838786199158633846839232380518000226177091162513684288935622605726938898111440574496081846251990172007196000766810811950659652739767280229232428695696225785396054193515343444741511811863614786598081345601058126630548530480290721154600961239691446056308122720477013070598811616218508462328145181529631328820884487418717648109472530237784114604197056677620305236521315287054821395272213923333797593796219618278774958581307738914636310481561977088023113623245508730614818508401864161186940824476466396971656994994518484441631511002210549610449284626971901933442735944408771757629202055151610864164728971449723360688791376550859949236318903031851954744382020339217979631112968369476327946449654205810874251424904963257529025397214742958242755700240125818131854717248839059544979887010269899711542261996613476205878160661365248499753298025380183842689294301586383124144548806843100557179720860314931402154830561257234427245580015208147872871275981496837998695251062095264005054031122531193037898519311008749352973900538073236918657932640406822796352914679706850679667614333659561962307881369723459969085601661348916342422024988555338055278508179244051312547251102545192434317965745536803590747781101641527903610168286120142061372816382626542063835251284699327241877260697287752499809901164150907697478432803695851059455940880014190170826647279526434594547969009658019984168201139346058183780241097718494823866145542172068274610424030230251360370691066380077271535646530603714763655268449443875208727746724942403828574436267152180038429429922587235340331560814780804534932981463338763118795853391698385893398449045153869687605155912525207255894862913005388999713688055049597779344364653834870601492807589532327264497282882909231188259144358027222610243088654795326575145374948777997692444603222924030477545753909064625183233760569732930080921322109529193252928306822338661858173557796007518257545447649617518533802032796635681502090378242055053969065472304082865315907595645951075331002150878742612687538084068968964831662936406884136819566694070778451504624754331328822188465565276547865877626798872677188650)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [413067246124965915809823018783625514271620792940368311668806095383,3644632100508856551023087981089,15324652449206824,1797660381739,15320253865824813,311057201673539447808240220712296157760,148997968449,133427401285,1846523040326,121503641340619854409,1834710438474,3387146614605033934805225116246,15223485031092823,1786386158168,337644682622688423273093138116352283226,121467801659600867931,15421421283807837,148459786851,123125328636371276388,15131114779873893,8318411522332272346358092396,119089606531404501613,126764729727234609774,4721985020816235739213540194724495856248,3268289863133344097525284803193,730416145139295392617681729139864373028979547398476410,70581075010332554258768285504126,567179788214572678761046820105851530,147386045067,3693336544184603277,4615343940339763719919879950990,123954087878666982035,15025548778312341,5070913132336882697309108834977,147386438309,122296565148254540457,127161046494980149931,1051739115552189626389164,8398524109233535368553403054,8345329897430965788102202031,126372767029025149616,8371927150906203168004215473,8068479389395420396321346226,8148270264377416997968908979,27585295333006009325259093646643892,305740289611161949215212099532488086198,38682441475266792854423040603865357403099840,128386126751916298963,8451413137669663191098036950,125911339736,38944454999495923014058473184826079,1041729071504341245629154,121503834854666343140,126764681347112178405,123918058929422537447,4971874301383395579727426818792,124314230557874655977,8451413137669733559842214635,244591987909763624186192053007472300780,121936281575574475501,150607008494,127161042247548441327,3367337155829698736964179202800,68800059097207241285037682954994,90989004122520579011160741663113041916900956967667,285804384960600707011213509683399037693,69235813985132034476676201386751,20402606851,1870148244228,41945271053836209382297112546185990,70581075010332608579074835452684,225985960004830868458990729612585734925,15623750214062864,69235813991036703948119510979356,4736615763168766612058005986942802563871,536111811079938383627946955227894562,133427139363,14730843690865444,135576195877,69235815202176403069772645077799,69235818830280045900932190638890,549169008486529847832570688017601333,147387618102,297765327136073585753056527721607205689,14590089022247738,297767761025218769955777777254577214269,15623756119839550,121900248380509000511,4446932103659464068746516370241,329669233399475295934678516137870136133,329669233399454743752807036890757108553,46710264651,148457952076,14827588903342925,127596536656289436498,249914985150582943811691784691282252628,127596536630517535577,1038482426519775446143836,297762730957926503398663511738679300957,244597423575720690355786573903255999327,24015571421208787734643801228252005,36997412994932236559293698757727081,1798197318506,314843287451682364179987028236702886542369756021,1785849222006,122296560900822831991,4646336825053666954309271387596708221836,1845984662433,1038482372476579113145250,196739374185455023465907422772568724387,1845986104228,1857798706085,140938351529,42269611266746657269405941041075115,730416145139295398599856786899428540779917382645846961,117432079554097222578,1031663868564554741027763,244597423456874819511891398246761239476,1031694024579704590013367,188762951406608727174109169737261257656,133425566649,1393956765705762571727413052665206011335615,30506536735829361033118341839623106,36843219267795362675362925625846748806222802,244597423595527730689330853911855600595,4391787067029118456021074385138985571290,30506011840789485154589468643824605,766336932783065860375465984920075613780220479194403808,64987088914678026340640730747873,3070233959825051595828614075362,8451637450077511537241461734,14836409692427239,69927251863552292394157164565481,4991683760158820886944415486954,111273192484488184173548,4375879086399143963267482381221332358127,128386078372599272433,8204768656978469433305568244,106551312390378294973429,36950963206303949658790159734962778324177919]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 25181210570948812556961737935649158157592389409048141618206912416009996488621424557428955955186977227476050829412381259590493400088233054138749190471047293949090254957003311960067709560139645668173991699018854912762668339050628757653020464759988625210762060884196404245731767650051780331037704121503185434010090586605658593459573188666376152272277999068081596863304272768270815779378301528044128912178680835806760100165368903085343106077606149482661419157288506064892169223072600825135017212507172539878066184219210276179165084551577780013973845074762634427771085629564665883766130405283500763184439129443833586514778924075554772488137727291426688017896596472652984702237739391009125669534985196352641152611931105483512409259127978390980199644298219532205920258591042656898967762488505361052385601431197875009498773143106952209567796447975946766169393126387725383248095894494151079286818011309748252210381394371311863269036336020603530425040555952525021314748529752526176553893251167483762290941874096175605012049443792735351842652579397862959676426716189626928092985696815454193645026805196820758575172535921839301230874849098300101815648510381735978600552730400780902360115465194630102340494783683118918458251101111731128902846652503862038617386709310763425693569378569588063392321904043024496482891527005772148530864097257504193489422066654632405905467053991260680052975150604097759831749643608535235006434676703446720264456046999665359688968729630343773969137627715277579060909864025947651634147073903075771545547213517374217439754576184450874752393512605172522671684072882214890765607462424151277040205648329736179435864601205276483286565683825380129221721521376155661998543244722144666255553688211482525449198738281842027166146289666163243595888057434833766371425283584335849256031942801642712580955201855360450996218388385487266554163911609932529122704921195335292319367690969849201915461097745233821016877620447970887254847485411559466369043582455117012157263284572928016190183171314254816137354515396711311310394217288758157257354245697607132573805415093211215327370366287278258609590281324221043592197857695292949827365937067857527027822065947587715129541298914496447614843200951997636806881004307504727433998277120473037904544344169987771127677124515279190411184666407554625176794727351971974455412316434009284960759431135609546881719674410043990654221182381948679305393526733107345346343874462414401627822971508284307502517452838490435923432694464845321698402558748392856036268791650010762045996378852588003040698031371082189455343249572456802023230253503508258309761260595181071535910504664027919485960852977523622489834954599059086846771532469771729791731696848099865543742744897256610523734445379186171916768337292158172742813125344984419664560763963853548548163526692022203469485642929864581521807796430166176004486808670057502950777024868313767782733187974578953846867579194802832118376318107994978012180314413208457686645910802022477729176903449436654529426592401930672414373409095230053452850333535044240993168742884407803923170620269884408469757901818476207894814849420775565287829910696745500835954406247379071993101115376040015474577601412468451495930535010785818727634586179841186836155542943268665705234158677717120665261926630476518355503084000140983657844305892754127166221794029137034019100278003438842478351719325755534410749488317409971593425184049310873353136648477824350607315101065687666333331715420778924928)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [11094042148707389125212196982588129715130015316061094699895519024148,11355677373321278302342028482546151815369861441515854358955063088155,11135179762640236692693262612083466847702174835520954657266349478941,8318655609919902329097786417,1377623211850386526378156541195948244702272,283144549279841255679351079270186554433,4575714142308998702820921644098,559878120757249813249022404493907027,135574623316,11169735358344164603151325564985767838359221165880239373609555039319,4338039321449963725856814863448,3961699507091521129016755229787,148459983964,123918058931033347166,4912455596463784758257938601055,303472702211391326654403684,303467979844908465599124585,69235813991036703948121926898794,8451637449356935600889205867,38682441475266792854423040459743572257477740,2931588308253025844315112641646,29857420400348812579478538015904879,30506536735829361033118351235912816,37970849813664483375029323816408178,29857420399141067405525622757692531,24015403004543931401038843736167540,38433018487753313394195782588405443281425525,297767842154857184562459473043582358646,3961659608259324778411347678328,4912437462133768681051288769657,4516285764802221305012859180154,3307908780684086572792720856188,3307908780684086572792722691197,2693854246634682870958395888767,3644650234838908665829292250241,3248480404358026903089244673154,3486193907448908483640414966915,3644650234838872628229737813124,3644650234838908665822849799301,3307908780684086572791647114374,3723869935610413541557664486535,3367337155829698736967937299592,3486193907448908483642564023433,4120135273887592216790255015050,4991683760158784831759117456523,4991683760158820886948710454412,288462110706147077643479683010251003021,3723878398533908756920509666447,4516285765982939033117445461136,4516266421989107470946063881361,4516285765982939033116906624146,4753999269073784576075503768723,4753999269073820604872522732692,4753999269073820613670763238549,4635142517454610866992379991190,4635142516864261006841076126871,4635142517454556817199781778585,3723878398533872701730916668570,3406956073380423191234962265243,3406956072347351475513652417692,3961620920271913868842934473885,3961659608259595000986596676766,4833217762395335503445597885600,4575694797429831507103957062817,4753999269073820613668615754914,4753999269073820613670764811427,4912455596463820795857493038244,4912455596463820787054957565093,4912455596463820795857494086822,4912455596463820795851050587303,3367337155829644687171580990633,3387146614605051960202073674922,27585315112239720600590357585597611,4753961791930654664802059719852,29856945013239396743135804331037869,40242826342706877899512577476957358,11107018054345552226680508951688139331301643441,10883939814321707678706251463424657362205643954,8451637450077511537240413366,1810011362488,1810548298937,1834173502650,1881960846523,1894310384828,44785719597174923942692205560665277,44947978874004137306083783570953406,44461379309302662587322272380753087,44785977091124784314196519618745536,44786076203709068153779755927016641,4736716538984698386314485026486460224706,348270310900798631922566016970902607043,578212002633638396551788109022762180,42513000181990477314493308056507589,578212081861802091551879200240178374,43486734183713736334517103643923655,4736724327786591513479189408769348867272,356253467677401254324693241615473317065,350936555694264008684753275828303762634,146312172747,146312369356,146312631501,44217812128272677170821682524656847,44217990394058842542234905365320913,44218069622222537542325996582737107,44218049870799285927118155486926037,44218168734806821381909232891008215,64987084078974747873327938901212,118260847289645667550,139865724127,139865789664,139865986273,139866051810,346284257709014385277914688663370732772,42269433000960491897992718200411366,42269789607494636109080268566762728,138791064809,138792244458,138790016235,138792113388,41944914447302065171209562179835118,343623854507069263137482427995545343216,343625801717446971383782336996761867506,145238627571,43893293574614250444038526504080629,43893650181148394655126076870431991,359576944572955039761373216648038552825,150606681338,45515886342906384077954306606961916,45516064608692549449367529447625982,144158790911,144159577344,356910292873400585096440762862724846850,43567685481380364176538565123380484,147386373381,44542588175880964269109152603313415,148459918600,148458935561,148459853066,148460836107,148461032716,44866651141003547727387346268787982,44867027501375695995801217406473488,44867086978116139380684467528078610,148998231315,148998493460,45029286778204909359192795416761622,140939924759,140940973336,42594209048568778996280188279067930,142012093723,142014453020,547221897164575450549104420306556189,125539552712201344287,126332283006326478112,69235813992955435547764557419811,37197079028481221888076584180623266340246821,558093268712135992523297119877666087,127989809983096886568,8615846824533484254498002217,118693294010553799978,123125280256248845614,2480176932285131734842653132977155543620942896928049,36843219267795729181776880734129774940722485,554523564621892117937061686239761719,554523564621893003380777224298435897,37202557447264359055945085551459665806038332,37676208564157865308875872086409911675753790,124710789224084608319,125539504332078912833,4586521565243464228630873813984763254084,125503519518209742149,125539552713275217222,4601143073207005451210001295472451392841,4586521565253371375722615702271308928332,127125013299914675534,127989761602974455119,8533633080181671171888518481,4362538939895184885602001949324589765972,7938768968997167688187647319,119053577583770801497,119089610778836276571,120710959421247788380,4391782442639704644331782232165142599005,7991968198422224904444122463,66314182397456707098240155227489,120674974607915554147,120711007802981029221,543652193074331871110774166021543271,36472992052585609469737219363277668569781611,3049092192575986951805936803254530428999021,2967424424514961720574726897470906058249584,2989202495997901782236382872346539223782771,3010980567480841843898038847222172389315958,3021869603222311874728866834659988972082553,4476666850645913939685159310715,366884128112706469727761943774568813949,368213356108491385600665750834849158527,364890286119029095918406233184148297090,27422946905149826026989548906583429,304413576891686011279253352534727824776,3961699507091521096030601090442,40080557174451183692190109838808460,297767842154864438560189090580207244685,36186334530542978556260243550868879,297767842154864438117377160818630595984,297767842154864438560189097180766672273,40080527450592056827302591338059155,26773998937976510772478590708946324,21905774882800077508576728058008982,38782482959815115313539482408293784,40729594281769217737377141439010201,4912454387537766925862673225115,3005520094411442905564027346306787143685533,3016409130152912936394855333744603726452127,3005544026357473576047363135114132470994337,3049100169323353699370675084865398802060707,2983765954874533514385707160238499305461157,2940209811908653391062395210487232974394791,2853042352466778826667104043907208446285225,38803229741518084215638617454737763683702187,2918412455503597612644984853413215176398253,2967408469316297797656129390274429104002480,2967429076082324593615180072895991424292275,362234994638955640049776236956856423862,2967432401262328468139465179081774431311289,2836744687442572381413774947629590805648828,2814930727371633718759206087874850406602175,3054520755248058044302753289776961766135234,2891159294473986312073595172158340036367813,2923821084786334027067485962253016234268104,3010985219048204716938492022647257755358667,3021877579969678622293605116270857345144270,2858492187249576219581111209844890288068049,1366734175297402195261932015607700364072403,29856826167367814509814035403675093,730414683503842707470013374334550686873569741094622679,1439801270833192471286136708969325537643461690304370136,730416145139295399929084812394907570286338637953078746,8615847119627069160855279073,1051739150345100409542115,659893331653958006471979160826178525357322985371863069931754395109,2447661063330048512720323292452462393105861654451688,2407469768303428076839559611747699690166747459065327,293835479073355183358706333811840356282884265456,528804409456555926211287964400588273,5980300600235012306422956313981657482305592861515678964904543288524721700836861,1345814584768320369539217279643976780565404139780985342109259263]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 38890769510747385878059208315152610994759038249728100805839756055920383582100494954215011458395215445683442397518143058693709949480616934302089765172382637930606927498864054537989476327564991352949831716162215651798679663120118652009318024071969358328041959823844719809681083963868369104678288687954730176901594719838135476954307416293941588598920715604923809423231988597677942381960704531934197346695048962941110163547192864378816469240399673817426270029183186276185275983710113915041648491371566161234719852038667462658000144923077036389262366794443068443251144494255949750457537462774263841212715210299842996552617628052907215626174946676126647670384312069239124838091368143662119761064288471556521888283310162899232848473766623178071235180892792833133450542428457289464127834500411620609846533720659715135389834514693639771141707197208149958883857798638803826373939211959839392251883833696819707929570438398520623753503920190032304484578766348580490225797415814994810495813162387571877749362645116640607441191931693146482557968040926201213912319116180477239857054490925916250499582484107633453890303116934780193502132302298755332037385770079808118617655562826641424967855010488449163511896790647284092248784361938286681453357585766242363921414991964027990224301217130910781305396512546184161689892602909762544143143195399687506478444254448876484770429565579799667871960147504933151714496215561900336349318096393509771829403755317293465450139831767211824441738533896058382272066781303815362919818063046273626412745470394122379256201013533441587640059394755090230730983316512492566416670772913213020231937077901404040081712616444483462602333487894228832163836680139996913005997497620319578850457900356750959149531425567752663909237893412137021961698616287938016984261668440822280174545868794896593516062262917450209632645398117258562524707638072094684795795282427391214459424157411459541877106453290646113686523578226288679810536364075487226907753027697680446884163634447299698716897031736761091840935866922300842363988079211324855098332017788322904676599967519730759683995707367713751891091919631031152534283035546394186975022265910533134600692888651595149002228032392347471602234956193063812684505934586784457602749036016979220257431624707945108657384851613573443382884155820580364609190348486181101604353307843440528189222077152642873611562506362378665662463974891992614919604796620464237279569647613108066406240820663680219526679397016446334814536052714421173307004300889689957659622599547103144786181507261253428657299053803503882187150852881075112168495218851225582865190539574586223006930486538026235978950414198262431665147633011409868400969760151130510190193201484049427705237060340791570621977596899458588663735330085607738506262261730686060148124954211450238748551390242872324806241907778122025048784741534177781922647717595717075756572514122190629051921013262534448393440268999267846348292104746473948992628918957896128552934783780894937712439229329723467177374313784394209668006984994993188319746923272986653942665996110634192289336964503793140908419083913550347607117602636740523758660929300630893601730601559703616476117831633572240745764362452578122354896668892906163883047749893191028598632762728165039687573528638955874795790420292397043225624791324813180532894373810241615971389792333594020802281414022462287927786972100927819715580797810160889855989237756134433222459007858937913782106886889771127318833531968103643789830736717203690329899738158497162403661729496113259180384296066484384761185796842617298166492560613226071607959016869740303566815407451305109741134167740165377685519390005175659132322280983696036747577102233294817939188225208467010037686915528993280707892267360674733302473398964449665426592618296843809809499367972922220199270929105370840789940135598085805224774011512829180154343058429358697080726148353360)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [27720473547615600324086912386631557475857929880966037686391140495422232082,69909253375505328485190044751381,8533844406189608695457748503,121899958107828459032,69691375927705657841269740213796,8207183557138646914501285413,1807661689774316348168214275873845123880491,294816733641491241712780483535047406038317897260,37970938956228087074861534895805999,294816711861425916779041456481378074230758938162,1051738321682768973370938,4601143073207005451210001302069521159746,4601143073197098295116248308012542858819,8615847119681389467405227590,68344497162750221343874805241417,29856974733472189069246165476152907,317876058045839865010221306329915910777189340748,11386941959910381217142972897014741474964533427537684906638655460944,565232676908339335781865885956937324,294727530660697443936843255392368363638593001086,19784816082871082288659580152102917457211040490095482495,294816869754438253645445808065645000018681239170,1051739150345117590460036,8534839054684247048303482504,1051739150345100408493706,547040583436076360967137283765540496,857411727762561820071517073124362265464420627433651456664096020115,2513061521995460340570549260325098151917284176795284,1017796322570415821774348220733730021187127873902843541,572681550304903623136531133438465695,302800885030518934490425875743902335055289292450,68297809619693227407303596332217601510976638589758493641774769,40242687687381390667784776989447863,559878120758468183801602772959041213,32535322462355480378041288624576190,1393962083591657975272665940582864705296064,366887455121130308600791643515655132866,2989207147565264664949718650439538203858630,38944752140164938215969236926338760,6100630836158211788224633481120054923801222702400501922513047821518433211750091,294816733641491566429409398266485777799657395919,559878120776602071095822210579633872,2439314167962716772951626198374783740024529,38944762012252738395109119047931603,8425041082045989695397926612,565394975812547989158280073147684567,38944762012252738395126713922524889,3010980567156293577258751758876491555903195,8424816769656296485252339420,8478009210553350222332925663,658560318515705160008296009703722559315198462221194977,1038482426519775445096164,112692685562221422453917425194896618833640752834509375247128297,29856974723800044138097053927773931,22068053988433535958433386604140268,1388517565720675346456196644174247984371442,4482691348861447499631096559309519951606,11026576461857120903357185874360454466589988848298517498953241564923,1041729107541934894618364,534546619115390933992235931892717312,1048517509358860717889281,69909257002875335211928843458307,2415424210763712664900197061250953437433021163738885,576495772315336434556851234006439686,8507248038050211569595913993,8507248038050141200851736331,38803245693227757678420338630653637400631053,29856826167367962137818616701556494,69909253375505382526183864833809,37402942344762236603158800780400402,4516266421989107470946059720467,27585225986601521151303505958016788,329669314529093158654852810641228863255,93319401991470221366436450250820976443172530160685885288016160382621468,69909260629505039838295317288735,8533844848983537250785597217,4565774347430590352562120300322,297767842154857184562441458645072877349,13756446302973850463474716114629110561622202650696199542568,570911811031784087508575155484432169,51427535058807914099621279434855414855743329600947376201013034,266530984253911661549220007126994261803,4763902792930310916362976630573,317876188716927786628864215040127484164979463985,38803181886794910105484822425181280501864244,570911811031784087796875900380321589,38803245692984348953718776664379713098782518,317876188716927786628864213859229603277596170040,38803245692984348953716414922621553858746172,2967432401262328474184094277154920304842557,2967432401262328474184832146917868686907198,570911811031785120832488057880516418,570911811031784087796805531636143942,70581019604872646338391249360715,11419293827322253826093745420911149172354455373,4446990141692481774895867893582,70581019604872646303198287337296,29856964820279730161315023364265810,343615903852027070285589522295644034900,739760164281273416682243886333029518757553619155449909805042309760874026838,175401517386083552689561918865833988542398756394840,297762730888598233683335595109912680281,2836760638908837119493196089317222885529436,24665990914442893041162545829457291687306368861,111085747517962432178375463102555456231118549840726582411827038,5546280894216463989604055258975,38803229741518044597930287319503132826179424,36707063115519100006278214761545669833496418,64551319513739737081937863481187,36429545106256601099439160871491428,4753999269073820604871717427048,70582531942292550267727252756329,40242836246230733993472114470328171,362234994718233369408034506071582578541,20179921358688810096661444559119921171994501206994163573,2967429076082324603288062675563905038325622,757343214718162339792506092133307110483648857649289082,36707044506083740391651230061104759637645185,302755973156740250628940431668663849072849950595,3021869602897763608088399082635996689438597,4446893415671782936603391170445,32453885830527166342785341260568462,362231911494812392124038972763471189905,493071807902209073531272196386977030584209420305074234480430241388851595417492,92410168423583638778480181546275187202305370010009252756068246,94017303240874187623720959104145949752459698901946896305788823,8615833542823565050775148451,200234333436561031715910377844959463587866887591846,7991961705168310958681954217,123125231877737224106,1359072412123719545925305634537305680832848839096061588670617529,8451637450077722649916708819,346271763368283752593004540962091112405,24309206231140994860516101056755233255442978775,69909260629505039908664060516313,5387824571549370783819202303962,24015403003335005581428613681813467,21128776455212704678148909593861314314544739547270780896,20718713073103328467641574239981580730975797313389303780,69907498015659915682935819311081,69235817621356081910089396623341,70580937397474190655024633321459,8533844848983805534307719156,70580937397621764607614309734394,36961719940942299986875685246590191115802622,1860304876242477933442474120970384705082980071804731204418248390988079830870169599]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1189327743247524317308976922298357267165097415051249489242309622080063765547972274752812150723734948441053193750860767913609343865448995621851858262252673440938154686727716972828817188349428010986982009246947039709999738523342468277223342288178120841158666867036801803447391655734731262454952150637181091075994107989044206813969782851569696093734583511561841678905465844295671876392162415668765568119584561597624490420921858130399528381838317673440398822167451361351035594340912047843592340871937869430047128936738865414218427086166156106373348466869602948724185727189376475016048132770509594915636984798484436513387000056803064699823317246468768949832234495940082037947000028452703754257118614669541439281575556065464987173216694852449859210571479661802226730437377279850217759099215254812198674191984642449987254951396897789460517300348241502313254499608064877585532542644967142915761178680063835728006488805342552240166148664107860966337412008435212188241114344079485182074395152256196826275942975037226468587602892021325662520006902853646915177507284396823257987539957835991456182444663599863850447691547287181536484292271081689913770400206583969647846728216464375335475052004423936478565956332025134494230284848440272020650726580601333268619328983122772296100172763161437804403644958441364551182495111234682548308791255652829988157752623537629235639552035317806873464014826602858333768830017739137557107287887608175309217818914025339114029317283548478092088642618547765192418744897092591912294034162617496859152286474205840486957889543938881660029337711470577815228291260602175427546029200600354928464531459560940832657082920251095806892396253384248915379245233443498069484746688840856545924251811782331740992942405978661913203648732377372465227520111399534796277423712604419719235575078455503551545028675714955726543587029617615958386819593200857550603156840940386545689923192084218577841029505295898127852650751896241579004021925952353090615964678038791024561727085886704849404700491533628146358929578216449501634207576753160202209297415442148736665698018375262692006100318418722868058187898315203526291636785966582877992245948836046579562797467240222339816434083779205238968950254606533359895886714556033323235089575318406207045109749250733258339653550606877269335572173829023967683248564295378638664184981700532258986487590048415904685315157573115386939440712360741965783512245494405733869704080963685820016415926377259935661297752150207251444125146828767682735610235206613056155022072033116489566046023114176343860971013721113914614362697763702124397727834103332430753292371082423587050944569079787519494900651681331766346503185270284482917080895253772392466262084369027212300725170272893529631528514789197698786273949498482605954987151214926637092705367271270853869376458274218949067734174560018004297646745121492252518752610792838382198122911836260419451576053053655649330104802783530987545623015622781122411428229651963732574999506560359883835518332952070186035616858419124792220416573787437948009630895360085157625979097413396804611589737659284986631392573076872497930958722368245271236947999312226064767281740974541099335709144243529277395373005510867614820664269577295191903746694851506672696660836973576511150881200658914883973205105035523483777224747565071989772575648971837985584138341079387590859647238878690227443618397812090545252342879791019290112874922306534377473346372128)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8609084113712498059213714584034211316054890498,32453915510864815857366645963200515,29856974723800339592255804840253445,108521983175888527780799955681024163878832344406025,37484091779335958738682413620369421,27585225986602111447105068570646542,9278160920829299200997259317290246734321031185,40242836246231324739686424162867218,2967430406040942752696154964602677319800851,8507037007568299095548762132,99837181208149500249581728456167318013463128884247032564717589,1017796322570415821774185911929627829851608266529937430,578199712603116866558250497722914839,68297883191452541133802219690258592717845600927767585813010456,2967419105087613117273942953059006972074009,174754417553949115548774891845488757754642878511457828739099,38803245693227757678416944285591501492623388,38944762048520955777469957113124893,578198365717096877491844785788262431,8615837084598515163938789408,92410168423583638778491075235531626676686739616450558042708001,37212286064288032692953225855205247503407140,6101520664511210800826827857841931368160675144463768235488242755703855785285675,367550121552175152984178522314863155245,417554255312260609213120149597791595119046174210405302070375115829588728464357548202037,6277859095411165738428906736566172373154893040637814347831,13364112482025311994312601148992771479673917780395671001152,11502127278922880606966847133268469696159639245671264206414485231682,11577820488559656084905975715666107819388845095490408880128521246789,559878120757253355600389289494288466,1346017634504032848377811846439780482711586213826503639946074206,1323520501884406984520224377147004206276275371913544540251854960,1408487350974601095339505622779543178884636855209809711418415229,4601143073355558255924246935057416067199,570896480361783624690214555511232642,92132864851464537567327490461112678102486181318077144340885020222789765,297767842768886324823196555219233151110,5467052735244370857320381159559,29856945022911246220119567628671113,297767274564311812705121484557294508171,244591987919657471765626453498810243212,244591987919657471765626490882205587597,4736722380605930410362078749169836005519,11725915898718732245399705148690152309043385888464389367421384890517,2504645057800341886315318076258040196667544,32453915510862602248077800548440297,1022704965791199582301434938476382049893915974381931043680813535329319434072430199688132663542,658570184945358283388359509822036546086384859497273595,69909257002873137182631265868050,235593717807554920243624414124103621360147600426156953480907478217675139037607002082023031212972313,29856964829951874786206165306415387,90988691901198763840966729332229237421823895902616,29856974723800339790471362243762586,3367343201196612512266693286321,562238000835905314859955004015566390381942673513257381158262725947145983661622966400289794329591368751555,93547300988429537395477800245157857901844151507398,50423664707686801003045281703829149028404971103978417768471025,2601583105045429134157837351178351560915644948429338639012009539633948666193732728392643514181100949559476477353883302136405148226665037535743]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 117491353604672806406406348006891976204878708559826241767933621709005852837341849746560519387119433798423374600187441915641997966571249209683555607379310364162825701953778026028846825375190065092201100491665494884999335429469477898519053821280481599052009738333068549791021840190179804764014397885567329403434890187164922751037037269861511225490873718321632733050160555969475405746114042709499261424557280791246440524039547952558434341185257698073435494694618367127787330680846483213808645080597089618690195329528965862259574166656068287730454084402151713659779522673707347750787310369238372749086857657389802237918690764660267151984142188111384596158528123118769688031852885833839787426056357131385763475649977223020318250563990417908801751588621587284697943538181612705278624799790896011142224580886552835902952548720262703044013431290466072057511239809380035438495669531206264541990538852091622784982932296454313424769616808810798223150328986757922081846998541618296224562043231727635932515577303499435441121324556734399305699335843172612053943815923982961323831198639826339370759894893371022792811577657342286732921676015679547487865214868580187823746040903572179163814454643999838482527358404143414899302873986339626336041049863142362934323726814234830789939923072057767464165182146607497939489790824600864801916844940254859238353898309468591300993152494879798885921099928403389294082811280931281595887772447945973397806308030018766970296051955475650582586687484986075759015093223090430872126695998447321845201011439688023401770337131413511615456873294689980459545194902137626116087783061261111248617546641887339785867229538579364683493367581311476884152453855286455983798929886761389552238587816347308962226469204497540740443082558406284583505962939316061151438498472032697991184244137736825001283878345603648587441526227985556320085001106116304118936404842983127150188578643398036522847131284038428836811932522635407099748342312658446327535408832648914176205204549857827041738070149963581478166414722053816326286534779420806898829000227597888099741755065201997588738904216002373060894160868959689223921808491301087922532075748821337399728261648791267232538231696401480260683818507132863964258393376690546700842131098565820087796894567748907060795066335618948544268529208526775209905461079843354724230752548831580170510853525253423450468014301972298157882032506000542375052483550994405301011906532409763878340060800951572370168498203624279056746680160761810844989976471419191128579438164053637182933368443958469787124639745180483792714523053317176805989279784238595517495316748839663539618579029355545823305650884827064281704265899747504007849784303546868616881778215467574322635758421828142845118000533998079427574911146975905142678300236203798410067949340931050686744991309273444939512586380415219516575003819858447378010661147162704504455773663032094149669928898095003681094864112627094408745847098560164460367309671512775667008745368740024276720886597879435380279003370264624684427013951263663515686001584444520545587901642737081702)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [317876188716927786628864217696602745967230753547,2931567749430542671314674817899,2439314162932590058354257566241443509443439,38803245692984348953718776376078966323583861,40242836246230734317731287641004918,40242836246231619887547615265856375,367550365178822037176870511019734178680,24309140885626566414948164072607541318466509689,69917103882853906500916520688515,1904775371551987708387763943126215073737570393230852742054683540535889120563665803,52814989167107077208823304210129216695449407965598320312269567524380633456527383438,95142064858633937793710543665526109064339018350808317816102980321123215,89116516775511461410398204753184154807362304286886678751048014497946512,15608428149029404757623347693931602132316258801400127141752629578765907378751088807728207462679848123734929,81921771140850322035014334436562278844715023493906247791830833684062930685927282986518656585841269107451630820242,83274531668528049974278675260312936972483416642077440037358233283665483084393297449953747208910895880398025366419,671103600564824497455495821568909525203978018113347617000967350990018294506744696144460850902177105200180347459967892,666178349790275187553960941556391573478343050704539436167473814314487579285307544818034067620316490745079518961179541,679722789420285789783181861590815940723839211078761933459581040172197046144259710965707721645433180496606797332847510,10802787842061353072177958837206882045695662186383326899769314483095,81320544239660220728674627403784208565706848761385717904929767195350685175497943224991949642254768319475455466392,82973918217932999321108821743923901832979329275817175093907700039309360329178627569190393737117645486409937689497,84326678745610727260373162567674559960747722423988367339435099638911912727644642032625484360187272259356332235674,11725915898718549661826896548621555678990977016005776311078145334171,94845505444893546244904458930683402603843699304489192204280744013568924,126620033829854377212475698035069042010255162898928670329692119653985021092529598223034281610837819069038697373,15456547098337508636167665130842574092434446231750995135382444870446053012542882718124589610803740222266273,10727094632424577594604339561172623743478241221861585304200084036514,129111906643947716389990323927441890770759270981754762525192726156906282421391506533073695343941957045515819939,38803229741923663077021279180273104057441188,570911811031785120832593610996784039,5980508204441517194231661308625589011922223077115324840039887818159142494903210,28272963882778205114601128186436469010245908616942985019945319237927410603,10727094632424577594238830254809243922466456336564182226055278468012,2529139779235554013403141593211739968210058610842541,2545216297246193945503382126371619081426273868815278,3644646609242095474844290685871,6446390549233829694652551494033813957024390189289813717104637182982277291940790,126620036075887465224031067875082266481662602445964731035822725225626851037212119048929895647226420721988246461,35992595757355279197165471778961211963579327,1038482426398829167844288,4391782118101368124384924857611285797826,739760164281274621983856795191153062164057084765021590684626476572015172547,362235157135993127840170233060392803268,36347989610424589054654002088647621,69691383182590831029883487755206,297767842471780715394705284837880634311,29856974733472189069246165207653320,29856964820279730161315023095765961,32453885830527166577005508574845898,11107018054345552196965109353937325662500133835,20771574463036098655009667813743564,11794852010665512724776031919876714806590216574301188758477,80390663881311665040075196497036445228904984976334,92449122852285727835649200568378213325508495383503,1393962083348150193603015755314243567000528,2472506591164674526294786343505337443062614201572307,126764632968600558548,69017936546041208619382311558101,3347538578714851589891679165399,4536115777825355249546074102745,364893450630520635944731459762251275227,362234994638950804198923845641690586077,26773998929514030035090420015406047,2891159294473837759268880926509956562263009,2858492187249576273982920702521973240077283,2967429076082324593615475382930757362555877,3010985219048204716938787332682023693622246,2853042352466709502024904062596416368909288,2814930727371564394117006106564058329226218,2923821084786264702425285980942224156892140,4912455596463262281318677257198,29856964820279730287415812662139888,20771574463036098654976681659603954,80553385211664795711911521978771629424676099982355438952160244,1017796328190263517451947144930920323470850181652650998,51427535058807914099621279434855414852116256994198309324037112,1354653332502007322667565233466455500536250322265565809638218748,528804409456555926625603736955886589,4631715317248716263610210615417923017727]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 460470217195064702187640372030662976937670726349051242293765810946139613967375386473874898619465995746408528299269096040281585678516830713177272813748071097325780034613950719036648734259761085332302233922325415564833425257604581341566883514065681910720462940287000614494193942844374400084179484360557014644285467333513384839650625395765079863909814268927639682422546992746965980433133799683620829900563547757787746850040153324552698327435289364796314270961140800415719427163135998320147391205466366946885954372060382236753708867350984468007753296606638104363930731017314979421848263380267196410440407186718049731457740638416997904166873714185309924605375192689695015648075455703979652307237759633170748693524207936991996858205109579971059893443444194153347082617273633975709306882550380272010655489532976712384895644813200418907663822386384206695134499381716239713175988488835318413211480967044842481552749040730397639671167245132914703765492062513347432697858922792370473165755708503823322626004912811374348422733544121496486651132983988267479130495358973298427911067392061952525365919155667304475253286087756010925890380757023695289189500297513221130036721671550174582792783879202368020080738529254983366230078495607269847754754557519903268792916640213805455501882304988248022017524041824304773963258742968749502437953835885993247212390626595226433973545485869795362786105838075609533048010131725001647668926621836254766007337420699292520851554303016810571687345895228448386401718787373301484679733377853397435078825050127511002302009621563418277710293938622430653905459917689032042483545658571080390843839467307462721619027328608623042366425220043137455671817236702848209347122782657361272785023038563259695419347652667916200297543861389627970369533615349487636186933070227601274780824166708721443480027844766706639120263115550123375106908672631140905823085467297550476297519213345746501237403750850550711646041767936884013906986179153680080937338163931730924304904768061237072784798578424005846757817386243823306539517830937576392423977656312365112840611004212541599998213139245991856973682171995715459172929896064041304328221214110701520185285268132756265648384843228831373900607879918811931024335122751695501003359572930256214167115103096937034655360593737625021092253912178371465075939583187491524665492312755697420041697877542309347825345931022749084895227948680556966768352499273330063896696857062802422653224587010491240307876367617655225101414282572638434383140847658495177352163273927216401735216305024487335036772931236890040704335876224301477003148998294349477332821776915114391817579439811372635937042850107926803585871830287479754718625613154026732276066143002982059979231246360049129315931221114762894597419167953317116576557075229276826057950804578127220022801383110763708465259479786143214242722251669047805678919072179691940671138288999200528870556264366893911652353197151374776201702348844023572744130306438250208862050420773777985783504608064598610774169209993891383668427759895764712441665076667036333625525613262808554853346156135158043308006545388527450868625)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [15456547098471020048128580017908780559744173695182630476840463173399050846787757347696166931845495472102405,71212020332159579052349119075209988715283188508127839815926909409355529808535128738578848353708348181816659808928957307911,28558900521253972311823613499907081,199140794345482287699634967885259408577796373584908,40242836246231324739649037546200077,4912451969686253803995791793167,32453915541088109462127916481747984,11247115250914162647683780910465910650196895741791099633777140079636,8533844848983805534306933782,220661827315511249523337508222084193304,8497326630073184473724254155297834973851000505440311995197197721207172534157004196334994042547370197026778808259288091,11725915898718549661826896548621555678990977011283409828208500120604,786912922321993559973336437132557098811973445342898840508068707853322525727,95153229608863167476497929191414468041399134141494120023481442573065253,11725915898914915619873364952073432577690924687548582017859670088746,11725915898718549661826896548621555679030595934146778559109027437615,23907765547115901946936268154591300055813758000,4362538615297403064660938753388801268785,786912895358758697688841842031859767656765805635190915272168157614153243704,64987074407568190938702355209273,12848960475441717924639210000659377071296364965872558775354,769575708520808446458127269275797462848319344390937729726844406534447930434,786912935803617220611994375157931773202089500336914692107647335904242146372,96058704692629422167726628393438666418801601857089296556208957115440198,776974380594695106053469681359898597594066102949873042228078678703335382087,8497326630219997509759586291897893150512292202602489128105533210047163837504876240765889162149536915942218119094836298,294816711862090774254985682672658989432220785762,15762970536239677333166332142246592154907310803974287691727741202424869962915217123172841245232780248456309,3383848527368834472050819923257217123756290667637022377728907589819578,294727873667317304495780719346931110335253421259,2552298234244830787799333479127190677137635992788773971697505147684202140012750747868816083333291203979397248212885675237,11614021589188713109583806599795667610392933277250797368836528119021,431274369206706904532748716203530915110963861984432570282582123181957977265240058993914,126832664798283917767624249752687990709138023737033831926875546789277300653128404764302597,1327738125577744043575328456812302820740901588799737922653887800,7282936671016809591081693598049454116393104474101715672390,15482503027134267305618195554224948402730497376936451395290507159703527369311879535948,1013673234705925423270739022056088659667965843138812446639815234437768230313970738409650483213070062640338091220305,15962307818293526352337660519050218917008398165766104117954564223645655073135643699887336502174427482529107,3383846868002769154981961610424531791706883920327597437650855025286485,69691375927707477293315879181656,1041729053478947349437788,3383873212548542171848273008215845084725646989133374993497839454231904,1948523903600280495958425729279958047883237156977929903352884118293170586715716409918250700473530162529,20317621485151840142732553073445414649214844175449693540,786912976241889708108182298912079011246370853967888272778529123027222895998,244591987919657471765626453490220309888,11280538137644085665926741493128881300747168591691749170561,362234426345247027546482342635132525955,11419370053895838861995490939502920824040463751,2967427747260402916223941404964564476468617,1652310916052453266335947548120672077939880207224315274,42513168605917153752087133043465616,27098557110554701905088856520334737,786912976241891315389607326338324282912733288194431752331345151084017589652,29032020262232822406584823949402002158589716545575955055001749485416035036046324622912517152157,329669233399483757972621903179025915296,2967430405716394486055687212578685037157794,24309140885626566414948165253199162035877813667,71887759826554323383376614756384038456189970947374394205584358212392103411673139492172486635431278607404998607182697176497,2003697565037834008704012213293834520927666,52141868039586709474175306483110501059266166928316716963711806862495132616891669939,786912895345593054145030540742034545913224836016324347878476141088854875574,52141868040470133006564498647902149809637626186230458912149616341555935717537979831,1948301961099540670130711286642086121344688438275146533646246548455857696912283771882095573573503655358,1631361387635002802742304345586505555779840617553239487,786912976241886895917564988371388369345242152064523965047490351229885849026,1948301961099540669462859555820085465548344904014186446954332440532837132782188756086824386359571094986,181246631905597228484180724154094885702326861012427,588838590235429086995857135308461674873987959649835186472368524020279435191793883594572440230110679772020442076093985190944243,304843548375501715119357163135484434200091958775,440670699039294539649827475961194634547171514074515927264468636591262297305822676528672456004857142460323218582145972915216744285335719824275945091616582736925341766505319210495]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 10543579956677650238498228847917411485633937690131224430945432417311425917127062700648387732326270454942651712898952675073521697911728031516895681773446185907636141948471851483478805226316644992123408049809698505413275016673484836379400466166501876113141615147462766887720029345997145211337457220899070646601113182757898922627827099585769391402903288513777972298176371157903172202194390374829179983060389066401949796332161638731427559141913004449664454561199090715972039168646707187422612180963389911216758658470757337185798571893491299000348851010036600198115788555884242824786054540097059492573676012428120039427642598502071458078154411291877666758404129002943011646784065557602396881198090577895963241781619117552764656917131039931699800798900360196090531350012418255512614006269711722152670279203535325563190558262929770581950111119794315051606178209195644357232835902231738732036199386950519051684309963335593170801659825226677000697165290143265980961771183637834573195535976955268305415263702661027028866378413441946002449493338821823013598351382538036669557995305480051154072577643618464820781624245293080482227318239735958805632453370289320508414615430280718784703295572246302093430513907548986570799765560336495222468865752617065278019047382069146697435211895026561275426461644026456282987579220442945398226710582061458611581428677844344949265185655384331404628337598735351269506578179372016856006280408724707345905396571202243504345564571318675748594351294578231402902544211245009184095609441175037282190713730710953513975283295118856324549382513961587119167839612896300666471912646964954861863855386064061916757057381695230020527935766559339681422653414058002336656176171255730557492414023404416050585616379859883017755547376939603007390756448113325473486207583957899037937932223936478771944797093617671510900060680202054732998142939806739900149118895623734054357661284056035871261126538306857540870870992336643053097619526145507417483676625764637904802664125586619657209144946163243538162394974760078098469793246022742807726099174195717494058528468954488377817079565060521447771112237341286396931526249947140461499293004436137718292021550826730609892362473247564208002823498626405166402494816280333692616364885796299112979650558117815801029309022362320841353335912771620511339134599199082097474646772383877439996731362072878168943699821864941436646898125571709158631170401117845762579131423736697852449341864689732741558685114269308946305880985623910159911313051623961933779114006424090660550488285360994709347757499860048985425513119617231065463999356932753647816039848297099677183517635454997693183171994960311752048362144444956868380193126687151004878166096442075196755663014574657653555991614921601957863940172339044006401709683521272241757665365942257864688973540262477797046205003295858973175233741989982003969714121642060935200869707250391561045632104285565998854644386930063724622923030356399670837679733944433014733688882012445754621438323600067174666048235108245926347621872022856048101142462661491531892265217653)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1948301961099540669462859555820085465533534559333054169279373627645341438381859761982116717271346945739,2967432401262328468137103725624361966477004,15960489665327437164239745481278140133772041453684215373449891352845001791751690289863265499167192544026341,71879657775652450816089244069351897409242650625814071619321129987042625147659372889040697597444713391201872268695552761621,302755962267704508990544910202945856366241226518,8207183557138646914501287703,413069857595534068501359030356843221499312330212811716026985193240,2472506591164683164654126553410762443638145026203417,170855614225362524923984194390643057996158481876311569702682,3010979238090566973903397581733790868414235,2967423095124686850580085631982524537347868,8262797686615782008771682077,170855614223901023286653291472439373162851903046296931507998,3383848527368834472050819923257217123756260957076079528602310010838815,174729762937691100175272340763691270079070788761973877219104,36957492328137551100760273772174541041278753,36961719938346111939897285362260465126842146,50970978431672329768806374240590147800110925619348832803524799022519657184851238691,37212286064125713933346909993214386425143076,3383873209937194290141452247794955484013865408675006881426857818955557,786912895358757090603600189079274299373683640056186234803544779995643748136,23238612482852622938003934053403255117115989802,130748331338363032843188394992241467211093935557221948447931244119668522398251013467594178049487941246294007609,2967432401262328458466435182585465026748219,367550689291269701597495466811256315709,30506001939687760614737651921854271,29856964829951874786206165037915968,2003697564794524332503186491130106107830081,297767842768954025997260547760104415042,786912976241891315046322338873658671262110591819687689305499077015194672967,40242836246231619887554211526123337,24621416663920423534979999540724736159853158218,124242715843538027032708391715199964525529613311820,297767842154857184562405401256725061453,6222076615052584137825683099428249147876908353828210792399594410812103702191954,196734181878692968323995854476166864723,588840859790985999317832883456513934229571732837425267252720958647226875749681949320590811869080690268799523995720631990722406,588840859790985999317832883456513934229571732837425267031730259360743990063773194800210785746476942519936074093010960773128059,2923809119218897618497927699180613781331836,1457899354204980612565920522952378729485481000473667009215991027620686379233864398332788644462098986063554326289730913710769307342220000729275273970819071]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 24023383105416900556477649400204825644361453489275316865536405445466575172071331184015750384765804566863165135533309799402564989922628423067057104292317722480594930363378923695343944071143443840393109549513660879670164926750797480650477053232356921855740413890027607212294098243755869933074374585458432157276697303320778850247666530403098244363479132248957264481264431325734471287016687178002214077157541728637099848076058107136628521502224566642596521395947793086895470463259519913752073787775592443681905824649973999057428999615039110122470954421795483787385944501397212423935602215472172617693907548227873117133209315366399308551280105310881097503139321045358911774729957238612731355690795394985061399439993682767809035323393567471930794416249110037827467386104916816813150597200491921573283845615501328036557298502270706594976904871349778201366616969814168326877005970719284516452961908146772328322408618590960683327206325761491894285135969103549657272067658737482939426866324827570427576493396167045886235125075597879121627118701879895660936968504386145071186958029113031837609631145862325092047480476859230936232795877230472878566612401358702135938198477999276933922926642466706228443765922046620593491067918401419359508312179599604300414113623400385299467338724310937497219409596545830391615958918538471352545869028133771848682173479454072293190212025480521489612201241319618478033133853887211110715566458245675901315541772286689084316901265039546954936500788075121259458784093638455921430776459593782117748250242532795459972048997624235105893674001134193942717532453765585481662219076963752761092593961529812387931927868074218305065534637322052079794578288897805978119568279466099988390096470197032743573745304891196342281455277933079421865516881451384196942603278968420716593725667790857490564414943441085794139391372167783593873680244634843673843741257207409225534471240302238783140464776170603815261985692152298157962455518742468076998406720337371269195840902871952421050655266570935329454811560171651788138782831869642250485807638256936450248465522643138845361408452530247471942622582121618828473368690464991854398620644044228855879203897888184210493142034292681694270909611105143793774670675782579747798719134117677731388262139242541996353393973345727637943215620239608420126188234410865578074081761024989001120410511974175402581505397972806069138893294301324064810057535943985265675707641836679042367328329521320546505448334468225637518712609771584858815760660059757180334813049895338635692407174892187894107981721043578665004564389187053439711115810835214356263139121042828006819955855870988452268385183745149718248590610933171824847402838393426984080106025751701086849740972801540399076378727750012888412513964893179178666751025895167321325372798125259935776376249402995248342679855597970161772234940041321833576330900837840725820818713990866668597)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [417554292385635127333491079491012668153418241235986592680672611606820073320541551960195,199141017445507029897238936951423518152067944718493,130748331338362365249451994982630523974866658181583871721506343709224008061870862048154937202922056036816888227,39516259762444862052503727044842368960250861627086277361529685661409092201154491247641038088476457620896600928108629458891403025293823]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 395873040607236919883862381634003622501750395944118886899364085838007515328325913347896070748024963309448767622283635903200601838716457009615472857307836457708766264805936359159759849442467340347811789526203414520608865264440002577797591098860002060395045073392769603465961753806844629909798786182392972755845506874466503257582085305281999082046942974071615403793603447667972460168211964823811123306374000257465305306242857910381637587820319598917955426084693944318925054494191108035512811326936608096679256161558950890357255395722521288672204740527470087735685870769171694799272580260507314244845802773302593353057802415078778112713588351243706115882641453018927630062248879549311711396512825653294962900852284493936323914483068265539543453475517182561869260089789876780885031665624248431775249544045580402543408589997199823874614191931935692067845447251667013490021632745852731317543508708493549711394229362125874411581934831038543160330373049042323719679322968654112770866964930554932557779995255230398057277488603108743915892847931910480539900706586793717593999961511156796413968070265080015595026368449169074952633225562882449645156581014872536506086836459717294261352714316979319209364669526381062659250133950753849978688125440306669887803795335734827621726666131662579691771961613947340080649522031879981464660381108940082605543007716588258210837493937703568287816943460007610465189936479254372343807369882843218595895282204306397700607485551651489565438485900282404918420163138386175415635438941646682444852350551822934179222325048583700038726675529999749639709931529346775233738969127421061213351075787829727191505705906858947520324674314100951394308797599718381240115676522060166533795501517035302655158793804288565515730409832011917893336189557937699862974190304047667088876863303715630713257412874179904345513968591398616238334960745183179003579671581852896218299968748718524057269862289240888588649587308945154650991148394573975729794946899139945802425182027554061531662940432549135722550753037811709441041847450761512995260369546629123344267609882525389494229099353064690649093675572664922253137789868606136378836230941689501216124201869522315141475352866986894280988566847095823316664355027470675161422846805128375232028805320156983589186635455191733930270750309789986035507293210474501187665814336706056187175177587668010797440731946203828811883212724601193180843263666921109856742725773496311136889721859566877615536659485872215864722636974436926523160402090272292480456584546939805494769183104068165609025583520732808183385489881612092558483539630353615126763192722386083616364236066692636607847761035755287185074995404171180948679209599470629633287175691818152075293954552989817241548482828928734169700281059785695129113828410170067836253650600670639877940748326404552)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [15960489665327437164239745481278140133650715110056379754732244074314567153445466520718088450189674948961126,11727192812450653778482735031440796012974433044108913884895423603562,557336846411164883012787883510893961783157393516741485232959977582940087021466719179067736834932719304182156253373341796246382,126620033835596110703457242338264050501742864617558865703374637210466446853516625832621483195349825107632694136,15456547098370895655819787357796513917267475939810628702354995074807783271421090798050199406063169124279170,126620040555651157005017355023963897381612710173782487718348052889036360645675811080037562194912709349061272459,1037271427273620770392040944427772030858639135430201072966595472065016430062142317399467657063617386862062117954445,24309206231140994731761874490338382261711119249,169496123933995178721324158484800250773,37484250253795317373405635171951511,570245947289008706083119350636040780667612254122317922553948259993436368864845884455747525607924590419435892550650788749353884,38433018487753313394195782588405443280937885,1886785534530214552900848469037823135943721278890458688327877030185649633905181966599225181666476663711,93547390332982419612670688378171710177963742700450,570245937198398325622155237791158748964762172907994627448730002237866639840735290235637231981976583974327402928373738944701372,8416059992549997190845442144773292054257441753237486818064064193252478541268633649518209745593115914651452351547810768,38268559753933190058983607976865965034837067490234783696945712543117518945257008374940973957986621662183293889999500447751836285379580,69610099755663858108176528811639227316120250229501918677180223407126548329962989214186549138605860121275571038972989776895]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 9083019796566724711207110294159327946746944612720487686504882053118532129338803796301061167711906056204077350147086727358784547203085256370133186359853213519599664939936267049203042357418721847022791376412817574088451492956118654647190209061787682421098979451990489349009884961415409579594327592789356941046715462227515246340130493795183672282949159610784678602677653526595454008953366307786361340401621738992600915247566124260194798460680128037201610338671233263617749020570222897090662619126527648098564351920941858892697724163479004829361108480435780013464578222432634914749419768368136851229374709502920675075140635920992839840311274654561945840149453473073891258477605451716773976228753367217256621109638056669434800148391326171289876485258664344259993030062672556891748183460963051749211332182334528651580934822663799392970552257564993646699716240613716023830462498888557823227093845492736061044246861779941746029616063029113041949186761389695060324911963131736398757243722639721381088757355882327616060637114020073614575814380043649097664957123388795690047134360432214129716447466030105294886337793749002954951433032297548837114411587444432783880252101973359844727814177822111786690829414664430912573916572827607065585230097638653151201082622899992637088425200423100532500248169004149288500659617965562398110311899661403805686592764787917978347720731139729569151979818356672650184415921262724140129669330379087988166863711976631192939460376899534294938157398478103575303606064953269450824975663551593155612292460099932439557123752164505554975848066290345436993733845465453349521309187121837482621400819236465983074216611515424159343638867019559897640107523752157378084454916366066947806865251690398903892182497451594038600408615093755802650787125572655052286864419083521370638808569834060996721412536920974371026875109530934028700506784748142710195784803288262625740987361762752655428643938420462411695903673663752748690625540843633129728216467270604395413249918758685484768365793488086261870817725876055206932851516214073072222150252180044249327633812768537323085656026871599948744193413322897775273930229453057310489228644199277701551263030037414707213524047273263255267492907378733023440344304544200510912440425610503135233172636096335647695536194551298829645837352499892619524156739606212352737314088140046041997116021265096219647211913359714968169752801903319434910117189986453272771033345671393258011272061326184503248212393141626711380227200508214629394539829282727458976298432437503932008979254619138881084966760040750326468265122820624282502117419590976733063250155437350254438460257811736829235491253253932270747809097829512692962225165055160359813293183679265149814795819162580137173487923035460506561697225328423034243432777524678870388732409014048814901965504696839182856960879072879486442749297560)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [125409066560338146413058209948267855763984322273769115337331061539993142373082593137854363847440691498796033066,37971087498152025915750356237788230,36660541977486899637512192577675138584127848038325666767490220501252803802995816478819925206020290686806558560281070425031251247342795,6183169650506246366938868555661725201682712973468553575231302803114620666520791,374382192000787029261813586721499310279063503979200586657179002864142174985243795145866316791787135558401512806280992228462666970,4671480333478339065577591542909841487916262476980637376524076380919281154321558811708095582982133253502098412889511352294726280415,401345445245683846440580338632960508639502427257877196855127040648165890257719738344790,8416059992164680461098864785967247546013782956011651465447724132586301602909438471288292332488301577848011075310691795,3410846321042611770998865012427656185443227122701845885258448493782498,40242836246231324685605844165338595,68944365922045847737497410636879989922975848653927397807419059716845374917058989067124049155176964851794067741287498491374,28636082517372307848478259182045320991236170019091996330365769522279831346634076414404982132602709126822787927171936063442849384382968562633602988405359889824393977152066123019269023231]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1159455215713084030895100982182707008201801234417574243310442879523492614851978446306546814153278422005493145109325234231391162732059669187968671131268534695756897608685023659167330153257357699966224974934929268897917805710450226227541249388620768493817240155596200045498529325588680816043404833387723081352849955705067813246533206436735457495487807482221812611916999135344880319246948036987816897569951295716058500796338613503668865426010595289149954554740465820878847381737862773777241323536398983052158474463063131703156577601582340786142104361831283632676899795472077118812528837240188948068823469034246717195950233445699324118209790975577015283953984456396555111549325656832586289256998072400296916878341272347164019864333593192432248593557777181836722257217453257722777069095945345964009727116720444304484789094137875693284357267998964445993427206242327945651898922134429176387236807116678138379584138762358072066257559405427924233155990328246303705465460794671503604837673537518114435065668063315592214007638693246160616095976444355949645134388681305977522372067341230256153294948150735409302371551639332513404476895993324551658599671949425655203063388888910190440938304451734581342314000128256493936645937938823301483141237612161951607646752704348303058375089708146054204758552299759568532936187805693158417315397939700008334722816321006049459008988939387191183763226575809497303166413531905503379539711945106555714391288347610573367508075890750964049821361359676515512096736599823370205860012853607181437130236979407865996511589505863909181557379209136905019708313301791939334274262787980898434034497717948316506167146900990467246812653863065482485890540070389894943306727154077783273831580999425108931940238217344968343390247730285225873220895050942407667061871487775986673263954767578132828646159460300985060587092037506462470021139033253552214243701329109503114064922085499409961593170785880012015437642467566997450601577794804355771418191181776282400310216539836536800017403445433535826318475257237150929233383724856904667714339976179349800519410429219015356453222183055168374359265974717209156650750771040636203938949563325277742309198114413410043583219303600333915048827545484260065698192752612141682042610133916206057520416798158976635562827789064282025512856816781890253507394864918247752927470284797054364427158705631768916901381127095002502740546992233875138733970666273929882904356800412858134164936526091757803652496991247614195468793519057710748200436814541452034620731718621777124761587410770052965656291421403805759727931440909437551135901350081243668102643065907079925178467454831856444121456050407322391325332165469486934988082640805204811221211390340676992994848651743809205256375931487350137853393888149766513895781943067993557336165741329385420)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [297767842768886324380366606657610851891,329669314529127011824483075406943397432,15456547099038391604545071758544958200445460975623973916476186196956947951233678361831296402551034142107325,125409066560338146404905092082064978967840584102851919425904593412918859248811306231238253401328112388353927014,362233777308130038105880238570134939496,6364974125926116931666434567746374016579993088611586844066705779493598786594666,28272963882778205114637059206242097507114417593229452390200580731978229617,297767842154857184857697454617018771314,4331969698036387108602809817832792106867,297767842154857184562405394659655296884,8609084113712498059210087806575367428530775925,2967432401262328468134889683972356111705974,24309140885626566414948165253271219629915744119,96058707983839992750487594623770968408458190945797256142807219453405049,32453885830529675334199533073835901,36348613544293942338454814940211070,69691372300930018442830211557248,95762143633183606042182127719184032139088604045540288926758653141297025,27720756735658906189004355172517953578277589959202102808602134417105856386,2918412456315052476086408713612968708614019,23417018484318924731353970279741602692564363140,11725915898718636464428401030636504912354188994140413196226248419205,8589247504806682855256205190,95762145279290765129985291227481450481148204353197530213829450387269511,27831225151697011553508835582400736880958723059254621500394869064202299272,69691375925493147428529279969162,38313243082525698025324901408893797280098187,28383364847921725613461657204140111505108147650819159204359995808326723468,229802758305416452849584236379881904179180476825781372689500460936385068640141,38313243082525698008399644209923057177962382,38313243082525767351176026633343068502337423,27720756735658906189004355172517969911165776701607063706076348639455848336,28052094519708376746240500758324886216212514610154367247786996129947821969,28383364847921726398099374127475206984581825383412778990472629745940014994,232516524847654749559053215713649300993355760892418260942544576412107885619091,38313243082525767351178093281168873294505876,96058706338133979488932670548407848976070977201410555508093031458908053,413070460197213863021207876577678616072065412849554484893977782166,3424327944299823833250764554439215423859656992338293253430578308556695,570911791224741243513593725497485209,24309206231140994810961018652428933074285668250,776974380583175768991315051890790506521656913394082912057826160521823496093,3383860045899117396221397685170884759604273821948079177662617176090528,45615444405499902315158577494722423618818175002452604449085138685657943877746676689393954166768641937789347034964495924570029,40242836246230734317731287372572590,15239610127334864102709394091529033425532570329399389939672040036446237724663752009668,68633102490760307509331885835166989300294133263226801511253690192103360447854365281820184199055910858,7339757813543833145588272391924516762720164598355351812022491518552447740994772354973350936931433937469810655,68633102490760306841480157727374749281278913488537884579614103791720529644952768451911283895533938672,3331472261167702394886075970877571361019978917705807062643276339063864560156898135799605237,758607605406361326437484632835618278682606492224087643105844639232243224322606970706450897592270948321055095133112461383768791047514761401242205330353224782268442623]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 192849041045459340356526713167371012030363000494121554893939239387440456317729446930852932590839546891202352940781639628629250437798832900121182086054131061849382839174590865316354309188383376413315446082961556184614343265628957476492786418290629220922738541984700786327792448366414898640944842946115752221593393529693755084468820234626313474960047552573925862439288460551924465541517378746964356207833488966081687848078146718383664106039449032332626497437590029721580059028642410268931242457391430096256616723994781341250284850278837921470143327986933241702935402910755206716518351512957051818893078820894137074598173602975923948046715346316005381757389935161373638159540342977101898136078412180131022858388197695720391941044549057567233863893913933194840886926163154028069721756789031375960424411541101444762620147485079546356319865113235870630931085846236795634753120327309319815249092197401010592209783239912921757629417856542805688745047786297035517493663290075529363186124556766651568216535873582021337466669576534227723662879061075886209562499385256713235913217348553939731290078207541245087843548340154340887684431963688354555645495282453095538943578883322889606807094481627040472783592515541516464979903879953836768982912858582392741684049388720858896768781985033744399336607271970847098503399336101833210337874614324893558684256231258778395006106452085717172040973208095548057026687141490887268218257134932151551810922964697092172287144480532810907701282873836289203339481962287926092055470678827081761412268846599013788919775738441668359366683332979906178917326453565558361684116034973570233697318895464381174201686460761550324104171947448024413656223898961397924730719837719490841803398478587264256190109974164012971756186362817274214143554467635496638776605172181951675626275525720064168220194728529199217792018815332017918987277818329060696822832584841021672747031577480843129713696938609710709869462302221841070393105189942427678080905637129389030017622363130249174548207326068280956266110482895376741886086674081101594079322874415359049091792856459111064738734270628275232244784050524490081634110047561849793628317707016189143489811934251042345115519689259138980552988415559513134713514723795555567821535855078045390464604775531047480079346987448206947993937847942356251442491851592545220788824861890043165809192152014376873200021915077352585125518598154941060452778578696552097238857535754097128613904494475002291590133406528983517247649114274909543392722172288662398120480877577623378786197640685256672034160441675220270349742776364225852335017889806279373441151562688542858076575156896410057305175254470826360371376506850999082056880738234132534240168191926261385788798596790095789567638223400250386037469086893548694800866638352670351262480879744445197101370478499626602243521250705677673499043832757880101960735182479111153060047669081339461189485230450349267349089998654529752450759179660290673014164163330190484783972662976926620058468)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [68633102490760306841480155013166333489140254321134437143845529714097936959986307417107146615608682666,1886785534469103473610813886449769765291439934058914636517898942666565420424550527606325080480974743723,170880134158404274163000056371296169616690684919009590552752,297767599320549958674641280493946939570,421299992245110934293307667042163161484195199087272797823608662197,32453885830527166613062892896102768,35737916336516325905704919169079069139642741,1948301961099540669462859555820085465533534559333054169278838387977852273424415714017382535990056430073,81210061156642115520382342196805927533935303886835703234889954081156144482848441555711100253752109562,91052689418165669180058602218835223678024566325855159198805921810000932979245633210216909550355851771,91599502099361422161151727775614629019362858683578462307912364461603421229045477191022787844611615228,93239940142948681104431104445952845043377735756748371635231692416410885978445009133440422727378905597,93786752824144434085524230002732250384716028114471674744338135068013374228244853114246301021634669054,96520816230123198990989857786629277091407489903088190289870348326025815477244073018275692492913486335]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 20834773740837561596553197967563258638699690720790217556143057725905520330479371629777560806876168794748085298258583765718901534879752092908318502743209301269499389832628542526793005637347497294879292591729300700555062693478042165715514509000811977691942817398129291396003399264244532256291138606484636638109825887625474809500545068202520928290112220777661530958934246739665474428754552111002461267373382513418389896443387659236677090142891044036112277016241867316092661622414665940905931010868780781627381571808761451859251435521550972624883467324932095990242868666489406621736353595863597173154260996944983326634085737360149671803425282400833167096629219896912137161045028471109115418036395996387034706454250184013766213023891041573105112297866957704807681183065871886473029863813888551786675586414218960193915548634132014234628295272934474695784700062158726032467094698461773351201183520505737273837764043088722481381552518143057969309619477426104650371569420236764570596037191515918183833686892217278012674827591786747575874094097440221443240947839366868513803958779574871548271149251733231195293017212749615662302571475718672652083934411923073356192264287815589986074845524264187304995032434780805446976625994618463037603480726686650405778353765471249549866560687365359588942706048022365496478291683146145716821649781532314926610390587553617845611907997512915458236882132089198477487705993467589112669798305650961773690659742274760959150093876798737530115113689443324512414449459721893798691763592541957553093413872269244426408040607623819364577249156937993214319876757960558529349014853501486013877345155645390335880904453470127103832858909726375919349551751733312692405752146675099874177215890545769099888838453470924655789205234573570600195731815559227604322110357073002193952612499178867503885006690267933715642327099329434066488224642396313536408372564096851684991194973855631935987275441400133914768121673509625968183540153733325307368471542812966282477247091916832830460002337097474462808211359594296801719368096352455676151533219515532044010893743969197907945449157756395194919722617214381053687048011939507325868503676145485551549314766469849470000660047235626054281173955922786893017927427797224647816453767178603421313541451591843478497304198451146736358776919251066886280981278842990023860663535495807811004876258012711748956499539572159530991800435678556250836616108215368570734485082806587381743054474386713887370701179945935471452227324240845696879215177467609041734793885897062835448958639245560500324482040956886713321131642237981721996436372979071531837842057228607932613001785255685307383986173934406071529289390330529645229772559813413048495609045180815695199070365268360194235946829408797707009791166318459278717697250406721466210718626532792775570472727425411947945785120280953)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2532094848953179389108803450861857957246421471801137549212922406543024794543940961257920562628423148091942664028276501001,11403541418212291050412252234665031568112480633588216291112497708105095061251941880246217993389139948361885579965397460159544821264001567,15456547919391010376589032595698717942091395284885557582806158755139145186319397937885945191719475869755947,1886785534497621977279496691657528004929171228313635194029222050175471386715511865803011794367542307372,4626778406756814727425548806627634540879634668481233845085893012980434559424747542596411614802003989232133693396672391593846745724,35992595757030730907555117495721552150375038,127867697082421102926749514413044632873842547666419139255086165654097803661098428875712070222589982265107917450,127867697080233852201966502488672130646724926301065969628033523986838259184820056401273118796167861448583785116,1047492174452153019849677241861169993951036805612562303650086467837833242002106062291625411948407387254721834232479,362234832399535420818180432880251021986,4605853699018879322664003577050349044377838211083628379162648689266772067989586373844316387453331900293294769,68632568404362791836986792302369383930632321783617430448637495666791873281878008196436600202257869746,368942858074273877312195201808677235590812329413311617207436148770346289687547758839322793489355024333682424329025950917270285236,776974380583175768991315051890790506521656670005167668237781073154808064949,37731153502362659411263517303196459371543250665637003280895734203643754800746299471473865035584708707114389973946,1886785534469103473610813886449769765291439934058914636517898942666565420424550527606325080480974744507,4605853699018879322664003577050349044377838211083628330018025097831050116944699458758761470642836799030930366,2532094848953179389108803450861857957246458538840183375616621158918665024490237243321740205614097091985626428330628721599,309093609491354905897070733747785395171686833354514572218022331509275889084558620216670867038101372542003230944635840,2532094848953179389108803450861857957246458538840183348650092272573348288713689129797331235789865966950685249457656802241,2532094848953179389108803450861857957246421483562928260682021090070426772202296079159902035041898607999215610659233442754,2532094848953179389108803450861857957246421479038143126546831732207778156025145038750283451425306876577198830433815604163,2532094848953179389108803450861857957246421480847394520883188294864757068370342880865093721780829731705411397360090721220,37731153502362659411263517303196459371543250503877323277329782525430394671867157805628581833935772253922217012165,4605853699018879322664003577050349044377838224247664788587673434936971882293413540645221773627274181447101382,2532094848953179389108803450861857957246436306759049810898871306019483222457395205348835480483620922792198088070734654407,309093609491354905897070733747785395171686833354622421877517312627513265802624469675022710722393010504930159350623176,123717140991211430209399146411756275516341865784972153405014851789923100571726263447971495061233330907804445641,129115360329519701829065800980088968169635879020526684186399413982724289705690564611302160315481890638593633226,309093609491354905897070733747785395171682308569474798482481660835168875267036849797530919211967525403456424732896203,2532094848953179389108803450861857957246421476324266035045586290276266396445812361776279338630007680883254539337383128012,122913740066140280969867482253487123478478213755392791766820412382129116077833705860549417232693844850273004493,8304979414635307720118859685666370786900951240690310802755313177229775909117602946827437831183430875628302411172522958,35988368146903161076877402135587592096295887,7991968493083681950412155856,7989550346296547512709917649,2496984468538263899079100090241191660062680987839442,2513061254157846213546818321830575488774772376054739,562238000368515542317383249151653936081279080108357518138143729850703910861272301841730213793690546187220,83274531668528049807372088043400514642020059363670321143109704067925289435042340640680437439393613287174109768661,83124224958915574403382240436944178091807007547842864450033065636612615309053100541723840482994729008535093488599,81921771156535371790702826371388037533790658082801804676230932659188124288194421018670426595821727432582742780889,81921826240823302645020920845010283876988702916030726478961237643101888222068677683504714946856310241230529342427,81320599339633201338681213812232213597980528183510196592060171154389642711639337921978008003269809453254353988573,4045161442007580173031054792092164314274288597823110928304721798595039762589388631420191968250413006996884932684574469086,123753841448556755709193340660965670044283167068089840372293723011331493265327421565222506119838079462003551199,2513061521766788595914296020260080204270648506297312,15761152383273612589500133118307548592897888660802495946126145044361460771818829643819293027023132504992737,1057713141914082027556866200530302047842689958714533735951800839468429415162854112035203617870450843379250508180450,35988368147227877705792133573959353435794403,37731153502362659411263517303196459371543471615909533799661170582514900504536549937595658884404068592526557293540,1057713141914078199801266747979973739528057630867222511435670120081799823985249789469468754562035687424325310327781,1057713141914084214807509496135294203984026632643775736232939592739645393915262467084660919276469569273779688942566,15004118660417514771802759006369243799297745059030805052227756378838847124111499935580492249089365204118503,2532094848953179389108803450861857957246451128146472160411938855954924539842585336886577394840781092885926716317578144744,2415138503574247623345879819772309110863357976620009,4605853699018879322664003577050349044377838196274087314127170718391725983531483667631067243395321305881488362,1057713141914082027556784713123369831481799515022410383063508699527208968144656057131661719900546345760602665888747,1027319037727376366321255887929978923697279324893809065432961965943705472240629593150409582702123681949891713674220,309093609491354905897070733747785395171686833354514562344794022240805970871497133598123610200569077447731768318864365,123753541322761303883429125963700073872749898767593210929256046412791936889310093177560783893962079733700209647,37731153502362659411263517303196459371543802899721017116555883853930607670573266494212873903027667888527397465072,38633434255163028212179010130390751604672476107756140412027297813543323517892890383370274054104053219042703551473,2532094848953179389108803450861857957246458538840183375608392631648595911069643272118361840032304289805454841342081477618,4605853699018879322664003577050349044377838224247664837732297391881934861174119964627411491592725721065303027,309093609491354905897070733747785395171682309452911817434458675035297494938747059633708250068336220736052167568370676,37731153502362659411263517303196459371543250733036869948919453262234417848697777470173155773563538865603041405941,1057713141914084215274846295793830838813173148343242251703217552819958298104378418261110799786088240556775221341174,754668003813254006599957076912545576370755235262597683125422328162799430647,8497326630183288091520713353376417064272124201723537636543074585705728551961716981681042180224783675008555306551716856,35992595757030740835254539187427234854054905,68034283009175400758395864777618634091354628594452032316194834998944015383531064463310542361439037741008200591032994343930,121299117040483270621615911127870613593125452950462538229096211037920039675778920492026830625612366140418403323,2532094848953179389108803450861857957246421476325039098056043372536354887737431096932471217521661053675286272814870539260,45615444405499902315158577494722423616331194555151421774949166499619097003045348018971013582549006372106418799697450695240701,1047463896449655229327298617106188793749967257429088904578927383626801892608290166712655792815009847204091768450046,20559846276795157035301078064345088382146776837052522178400876217657123185021139595935638589398404766671465081346817089793377147749205589853580287]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 8793518878322255494889640829543345974532256399115844773753800804707004682568524518434998208486672487175918703014678679068723504309853517752575468221168263063159645242485022457239435934717755066177946764655034392238111694169465039756373105159428059445777807578480419049665328743692677944794118788549482514634477828402286575503787068114609852461249368844195776353346896228065575224057758840824081025286408573988424028608623895850574076316443503965914912252884768687058689821682073316335244390443488329592335689949296535010173037422905696341304941636846723585265791280489676373910172640731935115777119048758924158009903509443960260489168011950163048290144842116181968790585712937363671068885235108160673976644790307638015391340681023622364611437852269708888939778207326774884673881294202081971436110151440171353212463561779238862873317117934995635413837032023818044425361578033741386500246328525488991639464342824933550585712978660395011933743932572543871457845822695448711695995879213645493914736781308670866691832789451506430381116043058325745773541952738478617092181310244851699535347783883397884653001147428990200504388978095062092885259337077021591907557960312856872863142177562749793379949337525665782897036607827710851851219048004828471752514234633432864660597795449696242675643109696895490770427246816799883096370825883222791467471092957167902941258645544282531836876402233271593182994290419085366776018767870912609162690169259467188043188578854700594992788393215123059571469742228373886430265683612554253150740662200392258158729535387374416687428176876514311615333399527786127418653267580764511085807814214398910410945191450044379838852069261002384157928150544754504682106458119936046303172619106955419864791785649958626781326092310327274972952887145688445448772133893164386324724337830713536808329478914498763360463980483135998770967941457695257035518827423871924822880657629981370096927123188939914259577927561603772408749829412864480171245532201707369407815016847353865109781614559901223346257877760387021800129614895275912742645709695274437389092692317902498260546369338744424087121936958966117868972706085709033523641619946582132872562102522488763626619060930003577298262575797884083984143995110582418429548143988306454779931788991338811679033635065403575565444830435116384444992681648723638733413067191808793568933360253340071833151483397153826033055067165873097946468092620679734278730068851560875871911485306189081180099371191875418104072844374515460530349818672875109817387687317687045189579904777019748865173200765212242754699257200874139121227145151461558512051167180598011372785622078629764814328553842792865753299792384488206159770948826886371753279760888412122602635527739996478477052991501175761340010674350899246517058719342049353805451705528002042999341705772847962020936839566310266071258361274153340568917766101142999118911146147188587674633939646051712572099078010951377332729913878256222897792927773747859575993614941753703512706300541360340868907889008946300840550018802959455329784215155259908861062756389365603353733962747557776977630996395689149881506140199448778751016029422112137877939111264167910)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [126620033833408859978674230413891548274625243252205696272481424774040676247106672833422107272126311930609642505,69610105912678613461844747788509893617298628274303306569649880738406036624992331502213600657984149773682808597972709911570,69610401427725086420438839881310634747573165513671817405557475000904051703708582738857821999688651640819009931723447315508,126620033835596377726292105522072809749021036346877697385479625881672321772652419366307982098875929837007121461,27720473542678483976772965934424626977788743459310700676655188949713660982,109478932124239123687034596447478268451062132796759971270667337,65442646013431767814490816621648,2532120709826934099187672920248566445590581182646592762952848530660393955809500726656026808922980061151689759363801656404,37731153502362659411263517303196459371543250733038516257043918216562073027444785937048583199549008215580430412887,32453588691065453448841339924098145,8581055893112037538608555965326704590446893511909380719719076257792452502380266807101458687932260807315354968528104548,4045161441706930026459515329468885227909711331364796858045907359592799200989301914161017565672802696828204589345570663538,38633434255168496739537429738300890531698118494682357505447974036699192638888556577097381759823879816952550632564,66314155801088675528019800075381,70296009876373811516281290467956364004940951649561757418704637859669239229665385763626453866962755248735506000829894208630,1240887219734907892456234813383229295045418211250509634454492805236365526458652115595413687379442947697784,2967419107278430314271948193896984103464057,2532094848953179389108803450861857957246458538840183294728552630196676527068598011059469819120871022183737398031250730261,126620047274611877073439801413084064041913365170294461241660520199415367664327510656194931195269706865858161959,37731153502362659411263517303196459371543802899721016714698761160504036890933438611230066083538401554620083186984,15608849740805521903182227043228894381985616766990539777752945785495922924578578699533393357480663221120302,126620047274611176113058089026908972939898553409016456292893307127614465590700478651031914319038265108847504690,126620047274611176113052120662293669323883993054192015851404313613871797826518886504487128711821180221687704895,2756206988555115471788294828404434071767652917549341753319935558702023906364303660809193376680946998490959037031491017798329187806538,1327738125565770325500758912847549505024449937186264447379942733,309093609491354905897070733747785395171682309121614506231150670199739550347389204318393473953858359428769364767255888,3287321710780495461451638214827993094306021455314032111800651370568387314005328646394457428,126620033835595910446524479633378524862897171461158068819412735839020435354401666862164367957465045832791338365,1628370059471126026589334428021918182617605791276871047,1628370059471126018613804184132073417548329652391521711,1037271317181201697710416298111906414343335212426669413370437046007915889757971010019891109871594077784734060097000,69617928442221291371932871284185263282488838276088109371852769395525531707481274228784351916088071986643391813086053772799]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 62188289225157973264302557998282499241796559254080285005820642748763613297415084261786794369536654794776400573355704126664385710658978353380181100864825695234741085938135679795294353855444860116620471281949475230365485665790227357910064260053835175011529354738732204921159290271618261867734581091753936882194698375378077772056732315414294674120225200234817435609318791088241408016072531829169328022474873206319924346439692174527907905543636203785929004917639514964843821584065458937032934411699481355214763152548594086824421050136599072185554950734268496211482491314713359023476194196706889905042039497443805560155777651822218745389122069493790941672875920547933014466250559536488411955073816330953436641383671044134067691102280488126457713425762717393429166889248915425890955895064600772135929166283596743777159443454539310801010696619782775840361875157201440956081221272392065703175692022939658663135081957612854034559999119768304528061197453803692817545621068102825849777855055165419349339494454422357780762734613928344984757076030575917853009097346836207860766947595089335349604969327899836616619667363914186885438476002579737425832113501543895189042625042182255904831918862610201200223465774341432738707580904690185757252074472907752530888904729805830081719869884084970331255840776274644249700779870834716952303443960827656280074899459846348575832334130485436867624774361822234925645003816147356745897812701426672085113673011326946936770483384275588982972940281787587490859922461884959148034085165958583134783173418116079563945660749597408513498974070642463362478902203940372084053689728579072027753245129378357257203940834245656920307689655148001662458437097244104851575486471300644624430048280933702907240705771954314383591854339577970938690711551490640991630013705937546784810868586789534819778914165118461113503153121372179258687362186156453079316260116738970263829287688576623742231023421556338870956180167177267700580205679355493271787722465539066609438122783943660236986078343767959477209641497660485542963339930492856632293678653659383353547992218603931713607680397646403020076156063730686273043681992415512001001786007910288205588338624302637140381549219103003992281748644652995255672646775728096292432974678265091577619611461462052345952995938246401072906894175935416216796198206900724005369966095970999522825016757906232847832944503205225910818082165480019693643011670787596274235338298374953877832860147211617241958568985503263033568221071747635182355524763536772506125362944793958804675402047148898992344149283191875524848631223420456031482792720989718353620308901686582199959501529040800657647125358193716702204103915346079158620358600110247826291177081208911802074454601504927678912878124950764665293635746857254951016918040545490093708807080151187870958572777071193267806660922103924907236151401602677947558993370250927759229258630515775238832892629363556519316532833013127808560561878511544989704634284442696191444357761621103451497186773985459096652295217944047215726974)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [15456547099071766401981335978582380414604360227414641123752904828463376951684583769672787739778629010304684,126634473470495543349972321208842376675409836077054090702821631655577709158877944226124430006622964741134462775,20742941203544556238370956067322290786903159329858452189330266387497709159809850693104605794398409954086087967787512712245149,15456547098337431226811271474732149322876757682793591819181659534409662539054068238585864975843030221303748,15456547098337431216864320968150240171073344873178583609384131209953783892208658957446802711902962074103751,127882591385776804346543350875850101363461164620983188039438704668299324718310642279863990463830274209248030673,15456547098337431216864320968151145128283502182198830232464723629053552532839133635927843137174333311528922,21040811904660858583326885266315398375459264202152025607824836345039331842974750756131686301807890113081600149043220465809290502259959388233117671,2568452260871365703954220982149088886403090105096105019875173821807067745796873871906006341815057172422761104207708141530441904778776951238655]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 20847804074224964684988041072034957014126492197805939323440325131599127089886560711928334292165980242607329729885907005281866446853841553071682284329187892179636472765260832042032933090925855183615655610965376701146453164915601602729743481151888342217298754941099069845107262548907948322738035784793424586206772247211623976546515094002610929524705007488860313028784104396053456515341589202405984227770878722361323878717261535742488132135776106019260486082601389763990528660333259673435894642372638442904188382321300406021431551327336319887701556773958672048278253368359304332884062469621477990721363992568648760823299464069739761371660621325846572486589549258335272261448561829763039468487923855540442348140398152290908537644139330535729612579388391877974239301273059815922696851005492754309299421474804142843441666246963755209520764736543908196228486571796940201573896345783012318780133880660076656403927413467241843970214781230044959713725432989249899552398679555578830975967610764006568022498450734382076696747391366929702977694422839028175724692469943442969198171491344881936471129522994436108550826481725373168254451472553465990643028965323962065196605543506427540328848900580820819372925295459006400439208186189368110510973208932942032710447422597100928109095580951977303945421773062449856975750517014198629490255586653246305438037330527242150771830885636377585104777295751526568579862447441202601100869110686620069753252122817825976637848109405508138751000880445028835786766606244501059930771076399000813505824435649869569193018816328460843252209841886614737867631572374840825697200853923441378632608491883734389084540992957763542321979220803045629894695512387903342816909495830786245394498757147338784909572447789808753633931230368224314492497392253532116706764707319153839794592886928860108755217455112373553779893246999305416108163078572331019491532062567630394566771633496542345928759417559820989152867359451798861580817780807151607021157460726594471166556228190110673303152703625511883887966302856461292096378271122353399302743525662435151061500747066755887140545663818428526186486527525011726292081204761571841585519224656500608103867873128266918188460665132215737416354683562240868949125143474760544404005415068634454715326146724638692126625197275863563999461059324726441017431288443053566572150561859918810799990331044349429284503580204104880368265191295580295296791531820006151498095690215571254330949360005920199923937909055977402727332886962658010057513287196498376286259869570444692920619139711671217823538333027750537778773044540921231016457438506503510631790973032739924202619035161279572892930819121446721249272324648462032559264929259589337892857325242493881621607502237721659352831473835546070871610602682296811308528250106640005005815218629829886379748091180993368172)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [8377999072797828053197015064234345198888764925191532583220318186639387571610406038173556771238237]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 350 s16 12288 (Replay.Compact.unpack 350 12288 138378262278262356565362375418365348645566963405493020290214847329726818319364193982211386516969951390556499110715718649190694199678230455390299099482195345242823059224241462261008786210560366049824697890539245647932724670983887614308316630528761841332012500786412010141234772064103877817844004662394194533198338570772557413363191271008772673882828345706342829213863303474235030601708663774191951475960731426016159952672326695935228271795222673125942648188100896339555974030825830622120202822471040587005402093139006565308534199702877415708663891583962178785214554395050234407208009984091822889391156613757168162188191316039004508755198474752561196417759992628217650628000932258458417035659668654498946010489498789158824439407147268176132193058783891230097300621591355470729649979793134060650442065151640771922948830459753167996227190869649124285322127799160898678776748994264521348738063520266478031566091200211031090039535789550042295763232239814894301341636453406762709798502940503110337058592561726122967281595034025674954197238865440011375520925788112520669078555794491127474371710892793438607045722503692974262481101127410280590226207848759022251727135559573514537868292655670472029835823038137587520971180261887819038667769165507099517341464732309931101606352548439010133077883732544250862284379758251428260334373035464965988775664797724535330512210920132406424949930273488678036272614116283093175983998812993957551200964656476439137237256923256875364008966168965259049002097629796716729203319217176557136561988381289321408325268903582379393919766398942280816261902076285175605311921356972884631537961615303367742122902252665476211070431178267054396668102994236648116822130217081279606021470903112205186630277268337679416445233665472590599260172685316568268172395082040458999130390705967253795202780013052935169703154305499637003051063567565912086388758158434279231147731620703976549817997154133553382691846206941340131731124226849421401497851996087493692841187172624450545786641540814081386333356673838548538573620743456023964554542953)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345755866212204890666336324391285967000113910252153168000232456808 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12637
  rw [show get s17 12637 = 3618503004345755866212204890666336324391285967000113910252153168000232456808 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345755866212204890666336324391285967000113910252153168000232456808)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b30 : f 30 = false)
    (b32 : f 32 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b79 : f 79 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345755866212204890666336324391285967000113910252153168000232456808 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345755866212204890666336324391285967000113910252153168000232456808 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=53 ∨ z.val=60 ∨ z.val=64 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=152 ∨ z.val=155 ∨ z.val=158 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b20,b22,b26,b30,b32,b49,b51,b61,b65,b67,b76,b77,b79,b86,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
    exact eq.mpr (j11.mpr trivial)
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
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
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
  have b30 : plus l z d 30 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 30 = true ↔ (∃ i,(z i).2.val=29 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 29 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j6.mpr trivial)
  have b76 : plus l z d 76 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 76 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j4.mp (eq.mp a))
  have b77 : plus l z d 77 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 1) (portPin (p:=z) (d:=d) (t:=l) hp 12 1 ins (by decide))
  have b79 : plus l z d 79 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b20 b22 b26 b30 b32 b49 b51 b61 b65 b67 b76 b77 b79 b86 b90 b102 b113 b125
