import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 102814740275227)) (leaf 58384713)) (.fork (.fork (leaf 4530727) (leaf 822053844696854088489839919116)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4342093) (leaf 132507057823917)) (leaf 442166977231)) (.fork (leaf 55401045) (leaf 70926889607261)))) (.fork (.fork (.fork (.fork (leaf 4211007) (leaf 124801482776611)) (leaf 48453926946)) (.fork (.fork (leaf 54122937) (leaf 1084509830362490931464203583542)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4440549) (leaf 139104664461493)) (leaf 460288582399)) (.fork (leaf 56875785) (leaf 87421577519247))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,(endC h 35 true (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 107212249784323)) (leaf 42686259806)) (.fork (.fork (leaf 53008689) (leaf 980510172086854270676569718796)) (leaf 43433863553039))) (.fork (.fork (.fork (leaf 4424109) (leaf 136905641205941)) (leaf 452905706219)) (.fork (leaf 56007327) (leaf 80814775779332)))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 125909316690019)) (leaf 54225993848)) (.fork (.fork (leaf 54696447) (leaf 1198399711211152762293703704676)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4473337) (leaf 140204578857083)) (leaf 472235418401)) (.fork (leaf 57662313) (leaf 96214717030447))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 14 28 8 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 106113677910169)) (leaf 39058595863)) (.fork (.fork (leaf 4972718) (leaf 846815667870933741150711365654)) (leaf 29140078370853))) (.fork (.fork (.fork (leaf 4407735) (leaf 136903761928345)) (leaf 445254361817)) (.fork (leaf 55646835) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 124806583574659)) (leaf 51407077454)) (.fork (.fork (leaf 54368727) (leaf 1143928535060736335292688089166)) (leaf 65426780774423))) (.fork (.fork (.fork (leaf 4456953) (leaf 140200686117039)) (leaf 464718308107)) (.fork (leaf 57269049) (leaf 95115071070253))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨(monoC true 16 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 119311441272983)) (leaf 46173003905)) (.fork (.fork (leaf 53582199) (leaf 1010224360840251973481320742936)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4424185) (leaf 138004481400955)) (leaf 457066963705)) (.fork (leaf 56367819) (leaf 85221748859011)))) (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 131403384741935)) (leaf 437334549187)) (.fork (.fork (leaf 55024167) (leaf 1247920940039696207939779362936)) (leaf 70925010313249))) (.fork (.fork (.fork (leaf 4506001) (leaf 703197093815532109814848192524)) (leaf 476665144109)) (.fork (leaf 58186665) (leaf 98416693764227))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩,(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 103915996946589)) (leaf 58399683)) (.fork (.fork (leaf 4555189) (leaf 827006209981051255601953816590)) (leaf 23641312026627))) (.fork (.fork (.fork (leaf 4407683) (leaf 133606032564323)) (leaf 443777786579)) (.fork (leaf 55466589) (leaf 70927023743073)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 124802288115811)) (leaf 50467438656)) (.fork (.fork (leaf 54303183) (leaf 1119161876109595754168954421316)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4456873) (leaf 139105067032699)) (leaf 463107498759)) (.fork (leaf 57072417) (leaf 89619526868995))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨(monoC true 15 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 113811198828687)) (leaf 43488321625)) (.fork (.fork (leaf 53221707) (leaf 1005271996146404660473263865878)) (leaf 53328528777233))) (.fork (.fork (.fork (leaf 4424149) (leaf 137997233135739)) (leaf 455456154355)) (.fork (leaf 56187573) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 129207986053219)) (leaf 434381398715)) (.fork (.fork (leaf 54860307) (leaf 1228113899115955198962762645616)) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 4489713) (leaf 7194383321030331514884)) (leaf 473846227747)) (.fork (leaf 57990033) (leaf 97318390046765))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(incC true 2 4 2 (by decide +kernel))⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 32 [1, 2, 4, 8, 16] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 106115691307167)) (leaf 41743278143)) (.fork (.fork (leaf 5021876) (leaf 901291679798411096616602468428)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4407791) (leaf 136905372803241)) (leaf 452368769771)) (.fork (leaf 55827081) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 124808731320451)) (leaf 52883652708)) (.fork (.fork (leaf 54532587) (leaf 1158785629363652716749034520660)) (leaf 66527500755017))) (.fork (.fork (.fork (leaf 4473257) (leaf 140204578398331)) (leaf 467805692693)) (.fork (leaf 57465681) (leaf 96211495673871))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 120407060602907)) (leaf 47245819920)) (.fork (.fork (leaf 53778831) (leaf 1059748007188411278803332268172)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4440493) (leaf 139100905971885)) (leaf 458677773053)) (.fork (leaf 56548065) (leaf 86322065793051)))) (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 132505178546321)) (leaf 440556167885)) (.fork (.fork (leaf 55089711) (leaf 2163392811492445440261135065858036871672676356)) (leaf 70926621089889))) (.fork (.fork (.fork (leaf 4522433) (leaf 787387293610801321311109300254)) (leaf 478410187567)) (.fork (leaf 58384657) (leaf 99517816152117))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 18 37 7 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨⟨(monoC true 13 7 (by decide)),(carry (leavePort h 0 (sub (by decide)) [2, 3, 5, 9, 17, 33, 66, 67, 69, 73, 81, 97] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 102815008776219)) (leaf 58384725)) (.fork (.fork (leaf 4538769) (leaf 822053845287203943693542785036)) (leaf 14844950634499))) (.fork (.fork (.fork (leaf 4358523) (leaf 133605897822307)) (leaf 443509318355)) (.fork (leaf 55433817) (leaf 70926889607285)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 124801482793059)) (leaf 49796268086)) (.fork (.fork (leaf 54155709) (leaf 1109271653573446052925511303232)) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4456849) (leaf 139105066262651)) (leaf 461630923525)) (.fork (leaf 56908557) (leaf 88521357598865))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,(endC h 41 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 111610833232003)) (leaf 42951385169)) (.fork (.fork (leaf 53188935) (leaf 990414902064831194602836918288)) (leaf 45631544647683))) (.fork (.fork (.fork (leaf 4424129) (leaf 137997098901595)) (leaf 454113813233)) (.fork (leaf 56154801) (leaf 85214097530891)))) (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 129207851311203)) (leaf 54628696190)) (.fork (.fork (leaf 54729219) (leaf 1228113899115946189564484649072)) (leaf 68725987057693))) (.fork (.fork (.fork (leaf 4489665) (leaf 140204713140347)) (leaf 473577759523)) (.fork (leaf 57826173) (leaf 96218475782191))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 106115288703129)) (leaf 40266702889)) (.fork (.fork (leaf 5014111) (leaf 846815668756404478836625522710)) (leaf 33538661785629))) (.fork (.fork (.fork (leaf 4407759) (leaf 136903762043033)) (leaf 451026428647)) (.fork (leaf 55794309) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 124807926014083)) (leaf 51944013910)) (.fork (.fork (leaf 54499815) (leaf 1158785629216065251710269030484)) (leaf 66524279136309))) (.fork (.fork (.fork (leaf 4473219) (leaf 140203907735727)) (leaf 467537224469)) (.fork (leaf 57432909) (leaf 95118293082253))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 120406926254107)) (leaf 46574649350)) (.fork (.fork (leaf 53746059) (leaf 1049828770395719859609753681960)) (leaf 53332555702301))) (.fork (.fork (.fork (leaf 4432411) (leaf 138005018271867)) (leaf 457335431929)) (.fork (leaf 56515293) (leaf 85222285795459)))) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 131404458745903)) (leaf 437603017411)) (.fork (.fork (leaf 55056939) (leaf 1252872095844639916863203786938)) (leaf 70926084087873))) (.fork (.fork (.fork (leaf 4506029) (leaf 742796666782183246296282071052)) (leaf 476933612333)) (.fork (leaf 58219437) (leaf 99516876496949))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 4 8 4 (by decide +kernel))⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 106113677861009)) (leaf 38118957065)) (.fork (.fork (leaf 4555249) (leaf 841863304062557166928214392852)) (leaf 26941189365801))) (.fork (.fork (.fork (leaf 4407707) (leaf 134705544077493)) (leaf 444985893593)) (.fork (leaf 55614063) (leaf 70927023824959)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 124805778268291)) (leaf 51004375112)) (.fork (.fork (leaf 54335955) (leaf 1129071441495703231432567619656)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4456905) (leaf 139105067229307)) (leaf 464449839883)) (.fork (leaf 57105189) (leaf 94018647187587))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨(monoC true 16 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 117110136316053)) (leaf 44025258081)) (.fork (.fork (leaf 53401953) (leaf 1010224360840220446634527490072)) (leaf 53331750395921))) (.fork (.fork (.fork (leaf 4424165) (leaf 138001528610971)) (leaf 455724622579)) (.fork (leaf 56335047) (leaf 85218258296859)))) (.fork (.fork (.fork (.fork (leaf 4292941) (leaf 130303738880045)) (leaf 435857973953)) (.fork (.fork (leaf 54893079) (leaf 1242968575345848894931856703606)) (leaf 70925010280481))) (.fork (.fork (.fork (leaf 4489725) (leaf 673482905652448238364382052364)) (leaf 475322802985)) (.fork (leaf 58022805) (leaf 97318524526737))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 107211175518211)) (leaf 42414448713)) (.fork (.fork (leaf 52642485) (leaf 950815326183454880137596502080)) (leaf 40134925950981))) (.fork (.fork (.fork (leaf 4407803) (leaf 136905372803301)) (leaf 452637237995)) (.fork (leaf 55974555) (leaf 72022508003331)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 125908377215173)) (leaf 53689057392)) (.fork (.fork (leaf 54663675) (leaf 1178586625400023222798062420060)) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4473289) (leaf 140204578693311)) (leaf 470758843163)) (.fork (leaf 57629541) (leaf 96211495673899))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 0 1 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 120409073868827)) (leaf 48051224604)) (.fork (.fork (leaf 53959077) (leaf 1079557465668652625655670014100)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4440533) (leaf 139104127590573)) (leaf 460020114175)) (.fork (leaf 56711925) (leaf 87421577420827)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 132506789224649)) (leaf 441898509007)) (.fork (leaf 55237185) (leaf 70926889525345))) (.fork (.fork (.fork (leaf 4522489) (leaf 817101480593356629586108497930)) (leaf 11545476112387)) (.fork (leaf 58384685) (leaf 101716973658265))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 102814874558491)) (leaf 58384717)) (.fork (.fork (leaf 4538755) (leaf 822053845287203942044074016780)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 4358445) (leaf 132507191861423)) (leaf 442301211343)) (.fork (leaf 55417431) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 124801482776643)) (leaf 48856629288)) (.fork (.fork (leaf 54139323) (leaf 1084509830362490931464203714614)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4440573) (leaf 139104933028021)) (leaf 461496689413)) (.fork (leaf 56892171) (leaf 87421711769627))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,(incC true 7 14 6 (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 107213323526147)) (leaf 42817151055)) (.fork (.fork (leaf 53025075) (leaf 990405230067978467210733617168)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4424117) (leaf 136905775456473)) (leaf 453979579121)) (.fork (leaf 56138415) (leaf 80823433846787)))) (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 127008827564131)) (leaf 54494462076)) (.fork (.fork (leaf 54712833) (leaf 1223161534459014884902752075886)) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4489645) (leaf 140204578889951)) (leaf 472369652513)) (.fork (leaf 57809787) (leaf 96217938927759))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 2 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 106114751783085)) (leaf 39729766433)) (.fork (.fork (leaf 5014110) (leaf 846815668756404478836625424406)) (leaf 31339772813353))) (.fork (.fork (.fork (leaf 4407755) (leaf 136903762026649)) (leaf 450892194535)) (.fork (leaf 55777923) (leaf 70927023825015)))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 124807791796355)) (leaf 51809779796)) (.fork (.fork (leaf 54483429) (leaf 1143928535577249675705230409806)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4465183) (leaf 140202699579599)) (leaf 464852542219)) (.fork (leaf 57285435) (leaf 95117218521101))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 120406925860891)) (leaf 46440415236)) (.fork (.fork (leaf 53598585) (leaf 1015176725534081272640691126410)) (leaf 53332287348821))) (.fork (.fork (.fork (leaf 4424189) (leaf 138004481663099)) (leaf 457201197817)) (.fork (leaf 56498907) (leaf 85222151577731)))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 131403384971311)) (leaf 437468783299)) (.fork (.fork (leaf 55040553) (leaf 1247920940039705221736103870584)) (leaf 70925010329633))) (.fork (.fork (.fork (leaf 4506025) (leaf 732911281978543932467369525284)) (leaf 476799378221)) (.fork (leaf 58203051) (leaf 99516339658901))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (missingC h 1 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 64, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 105015105675311)) (leaf 9328181252)) (.fork (.fork (leaf 4555235) (leaf 841863303177095435342177665044)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4407703) (leaf 133606435217507)) (leaf 443912020691)) (.fork (leaf 55597677) (leaf 70927023808609)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 124805644050563)) (leaf 50601672770)) (.fork (.fork (leaf 54319569) (leaf 1129066605497276867736515969096)) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4456897) (leaf 139105067163771)) (leaf 463241732871)) (.fork (leaf 57088803) (leaf 89620063739907))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(incC true 8 16 7 (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 114912858284177)) (leaf 43756789853)) (.fork (.fork (leaf 53385567) (leaf 1010214688548219814063071363096)) (leaf 53330676293661))) (.fork (.fork (.fork (leaf 4424157) (leaf 138001394393243)) (leaf 455590388467)) (.fork (leaf 56318661) (leaf 85218258280467)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 130303738617901)) (leaf 434515632827)) (.fork (.fork (leaf 54876693) (leaf 1228113899115955198964373258352)) (leaf 70925010214945))) (.fork (.fork (.fork (leaf 4489723) (leaf 653673446877058986333161201670)) (leaf 473980461859)) (.fork (leaf 58006419) (leaf 97318524280879))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 4 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,(incC true 2 4 3 (by decide +kernel))⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [40, 64, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 106115691372719)) (leaf 42280214599)) (.fork (.fork (leaf 5218508) (leaf 935920755438411884356153589818)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4407799) (leaf 136905372803273)) (leaf 452503003883)) (.fork (leaf 55958169) (leaf 72020360519683)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 125906229502117)) (leaf 53286355050)) (.fork (.fork (leaf 54548973) (leaf 1158785629363652716749034913876)) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4473269) (leaf 140204578660475)) (leaf 470624609051)) (.fork (leaf 57613155) (leaf 96211495673895))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩,(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 120407194820635)) (leaf 47380054034)) (.fork (.fork (leaf 53942691) (leaf 1064700371882249584611865968782)) (leaf 56628003282983))) (.fork (.fork (.fork (leaf 4440501) (leaf 139103053717661)) (leaf 458812007165)) (.fork (leaf 56695539) (leaf 86322065858587)))) (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 132505178595473)) (leaf 440690401997)) (.fork (leaf 55220799) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 4522461) (leaf 812149115899509319876720771140)) (leaf 7147429601283)) (.fork (leaf 58384669) (leaf 100615985504407))))) :=
  ⟨⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel))⟩,(incC true 18 37 8 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩,(incC true 6 13 5 (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(endC h 13 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 103915459813421)) (leaf 58384727)) (.fork (.fork (leaf 4538837) (leaf 822053845287203943693542834188)) (leaf 22541129293829))) (.fork (.fork (.fork (leaf 4366867) (leaf 133605898084451)) (leaf 443643552467)) (.fork (leaf 55450203) (leaf 70927023611969)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 124801751244899)) (leaf 50064736314)) (.fork (.fork (leaf 54172095) (leaf 1109271653573455062324326301760)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4456857) (leaf 139105066770555)) (leaf 461765157637)) (.fork (leaf 56924943) (leaf 89618989211651))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 8 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 113811198713999)) (leaf 43219853397)) (.fork (.fork (leaf 53205321) (leaf 990414902064898750246649135120)) (leaf 46734412161093))) (.fork (.fork (.fork (leaf 4424133) (leaf 137997233119323)) (leaf 454248047345)) (.fork (leaf 56171187) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 129207851573347)) (leaf 432904823479)) (.fork (.fork (leaf 54843921) (leaf 1228113899115955196763739390064)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4489693) (leaf 734096635537178628)) (leaf 473711993635)) (.fork (leaf 57842559) (leaf 96218744217647))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,(incC true 1 2 2 (by decide +kernel))⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 106115557138605)) (leaf 41206341687)) (.fork (.fork (leaf 5021748) (leaf 846815668756404478836625522758)) (leaf 35738356211759))) (.fork (.fork (.fork (leaf 4407779) (leaf 136904835670185)) (leaf 451160662759)) (.fork (leaf 55810695) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 124808194449539)) (leaf 52212482138)) (.fork (.fork (leaf 54516201) (leaf 1158785629363639204299945443412)) (leaf 66527500754985))) (.fork (.fork (.fork (leaf 4473241) (leaf 140204577906811)) (leaf 467671458581)) (.fork (leaf 57449295) (leaf 95118829920301))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 120406926319643)) (leaf 46843117578)) (.fork (.fork (leaf 53762445) (leaf 1049843277800734667185862017064)) (leaf 53332555767837))) (.fork (.fork (.fork (leaf 4440461) (leaf 138005018534011)) (leaf 458543538941)) (.fork (leaf 56531679) (leaf 86322064891931)))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 132503030849709)) (leaf 440421933773)) (.fork (.fork (leaf 55073325) (leaf 1257824460501553204927940493436)) (leaf 70926620958785))) (.fork (.fork (.fork (leaf 4506097) (leaf 747749031476021552104815771662)) (leaf 478275953455)) (.fork (leaf 58383297) (leaf 99517413531813))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 18 37 6 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 106113677893785)) (leaf 38521659407)) (.fork (.fork (leaf 4563499) (leaf 841863304062557166928214507540)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4407727) (leaf 136901614280857)) (leaf 445120127705)) (.fork (leaf 55630449) (leaf 70927023824991)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 124806046703747)) (leaf 51272843340)) (.fork (.fork (leaf 54352341) (leaf 1134023806189555049689116655690)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4456945) (leaf 140200551768223)) (leaf 464584073995)) (.fork (leaf 57252663) (leaf 95115071037483))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 118208171548823)) (leaf 44562194537)) (.fork (.fork (leaf 53565813) (leaf 1010224360840251973481186525208)) (leaf 53331750395977))) (.fork (.fork (.fork (leaf 4424177) (leaf 138003407855771)) (leaf 455858856691)) (.fork (leaf 56351433) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 130303739076653)) (leaf 435992208065)) (.fork (.fork (leaf 54909465) (leaf 1242968575382764907675556429942)) (leaf 70925010280529))) (.fork (.fork (.fork (leaf 4497955) (leaf 698225385127853240133640929290)) (leaf 475457037097)) (.fork (leaf 58039191) (leaf 97318524526761))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel))⟩,(incC true 3 7 3 (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 107211712913411)) (leaf 42548682827)) (.fork (.fork (leaf 52822711) (leaf 955748349207967563039883952259)) (leaf 41233498071043))) (.fork (.fork (.fork (leaf 4424089) (leaf 136905641074869)) (leaf 452771472107)) (.fork (leaf 55990941) (leaf 76424849481731)))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 125909316427875)) (leaf 53823291506)) (.fork (.fork (leaf 54680061) (leaf 1193447346517305449837751713954)) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4473301) (leaf 140204578791547)) (leaf 470893077275)) (.fork (leaf 57645927) (leaf 96211495690287))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 121506572230797)) (leaf 48185458718)) (.fork (.fork (leaf 53975463) (leaf 1084492905179650891422031331382)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4440541) (leaf 139104396091565)) (leaf 460154348287)) (.fork (leaf 56728311) (leaf 87421577486363)))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 132506789388489)) (leaf 442032743119)) (.fork (leaf 55253571) (leaf 70926889590881))) (.fork (.fork (.fork (leaf 4522493) (leaf 817101480593356630685620125706)) (leaf 14844279480323)) (.fork (leaf 58384687) (leaf 102814740209691))))) :=
  ⟨⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)) (by decide +kernel))⟩,⟨(endC h 22 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 102814740275227)) (leaf 58384713)) (.fork (.fork (leaf 4530727) (leaf 822053844696854088489839919116)) (leaf 14844413698051))) (.fork (.fork (.fork (leaf 4342093) (leaf 132507057823917)) (leaf 442166977231)) (.fork (leaf 55401045) (leaf 70926889607261)))) (.fork (.fork (.fork (.fork (leaf 4211007) (leaf 124801482776611)) (leaf 48453926946)) (.fork (.fork (leaf 54122937) (leaf 1084509830362490931464203583542)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4440549) (leaf 139104664461493)) (leaf 460288582399)) (.fork (leaf 56875785) (leaf 87421577519247))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 107212249784323)) (leaf 42686259806)) (.fork (.fork (leaf 53008689) (leaf 980510172086854270676569718796)) (leaf 43433863553039))) (.fork (.fork (.fork (leaf 4424109) (leaf 136905641205941)) (leaf 452905706219)) (.fork (leaf 56007327) (leaf 80814775779332)))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 125909316690019)) (leaf 54225993848)) (.fork (.fork (leaf 54696447) (leaf 1198399711211152762293703704676)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4473337) (leaf 140204578857083)) (leaf 472235418401)) (.fork (leaf 57662313) (leaf 96214717030447)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 106113677910169)) (leaf 39058595863)) (.fork (.fork (leaf 4972718) (leaf 846815667870933741150711365654)) (leaf 29140078370853))) (.fork (.fork (.fork (leaf 4407735) (leaf 136903761928345)) (leaf 445254361817)) (.fork (leaf 55646835) (leaf 70927023825007)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 124806583574659)) (leaf 51407077454)) (.fork (.fork (leaf 54368727) (leaf 1143928535060736335292688089166)) (leaf 65426780774423))) (.fork (.fork (.fork (leaf 4456953) (leaf 140200686117039)) (leaf 464718308107)) (.fork (leaf 57269049) (leaf 95115071070253))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 119311441272983)) (leaf 46173003905)) (.fork (.fork (leaf 53582199) (leaf 1010224360840251973481320742936)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4424185) (leaf 138004481400955)) (leaf 457066963705)) (.fork (leaf 56367819) (leaf 85221748859011)))) (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 131403384741935)) (leaf 437334549187)) (.fork (.fork (leaf 55024167) (leaf 1247920940039696207939779362936)) (leaf 70925010313249))) (.fork (.fork (.fork (leaf 4506001) (leaf 703197093815532109814848192524)) (leaf 476665144109)) (.fork (leaf 58186665) (leaf 98416693764227))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 103915996946589)) (leaf 58399683)) (.fork (.fork (leaf 4555189) (leaf 827006209981051255601953816590)) (leaf 23641312026627))) (.fork (.fork (.fork (leaf 4407683) (leaf 133606032564323)) (leaf 443777786579)) (.fork (leaf 55466589) (leaf 70927023743073)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 124802288115811)) (leaf 50467438656)) (.fork (.fork (leaf 54303183) (leaf 1119161876109595754168954421316)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4456873) (leaf 139105067032699)) (leaf 463107498759)) (.fork (leaf 57072417) (leaf 89619526868995))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 113811198828687)) (leaf 43488321625)) (.fork (.fork (leaf 53221707) (leaf 1005271996146404660473263865878)) (leaf 53328528777233))) (.fork (.fork (.fork (leaf 4424149) (leaf 137997233135739)) (leaf 455456154355)) (.fork (leaf 56187573) (leaf 85218258280459)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 129207986053219)) (leaf 434381398715)) (.fork (.fork (leaf 54860307) (leaf 1228113899115955198962762645616)) (leaf 70925010083873))) (.fork (.fork (.fork (leaf 4489713) (leaf 7194383321030331514884)) (leaf 473846227747)) (.fork (leaf 57990033) (leaf 97318390046765)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 106115691307167)) (leaf 41743278143)) (.fork (.fork (leaf 5021876) (leaf 901291679798411096616602468428)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4407791) (leaf 136905372803241)) (leaf 452368769771)) (.fork (leaf 55827081) (leaf 72019286777859)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 124808731320451)) (leaf 52883652708)) (.fork (.fork (leaf 54532587) (leaf 1158785629363652716749034520660)) (leaf 66527500755017))) (.fork (.fork (.fork (leaf 4473257) (leaf 140204578398331)) (leaf 467805692693)) (.fork (leaf 57465681) (leaf 96211495673871))))) (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 120407060602907)) (leaf 47245819920)) (.fork (.fork (leaf 53778831) (leaf 1059748007188411278803332268172)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4440493) (leaf 139100905971885)) (leaf 458677773053)) (.fork (leaf 56548065) (leaf 86322065793051)))) (.fork (.fork (.fork (.fork (leaf 4325661) (leaf 132505178546321)) (leaf 440556167885)) (.fork (.fork (leaf 55089711) (leaf 2163392811492445440261135065858036871672676356)) (leaf 70926621089889))) (.fork (.fork (.fork (leaf 4522433) (leaf 787387293610801321311109300254)) (leaf 478410187567)) (.fork (leaf 58384657) (leaf 99517816152117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 102815008776219)) (leaf 58384725)) (.fork (.fork (leaf 4538769) (leaf 822053845287203943693542785036)) (leaf 14844950634499))) (.fork (.fork (.fork (leaf 4358523) (leaf 133605897822307)) (leaf 443509318355)) (.fork (leaf 55433817) (leaf 70926889607285)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 124801482793059)) (leaf 49796268086)) (.fork (.fork (leaf 54155709) (leaf 1109271653573446052925511303232)) (leaf 57731273482279))) (.fork (.fork (.fork (leaf 4456849) (leaf 139105066262651)) (leaf 461630923525)) (.fork (leaf 56908557) (leaf 88521357598865))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 111610833232003)) (leaf 42951385169)) (.fork (.fork (leaf 53188935) (leaf 990414902064831194602836918288)) (leaf 45631544647683))) (.fork (.fork (.fork (leaf 4424129) (leaf 137997098901595)) (leaf 454113813233)) (.fork (leaf 56154801) (leaf 85214097530891)))) (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 129207851311203)) (leaf 54628696190)) (.fork (.fork (leaf 54729219) (leaf 1228113899115946189564484649072)) (leaf 68725987057693))) (.fork (.fork (.fork (leaf 4489665) (leaf 140204713140347)) (leaf 473577759523)) (.fork (leaf 57826173) (leaf 96218475782191)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 106115288703129)) (leaf 40266702889)) (.fork (.fork (leaf 5014111) (leaf 846815668756404478836625522710)) (leaf 33538661785629))) (.fork (.fork (.fork (leaf 4407759) (leaf 136903762043033)) (leaf 451026428647)) (.fork (leaf 55794309) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 124807926014083)) (leaf 51944013910)) (.fork (.fork (leaf 54499815) (leaf 1158785629216065251710269030484)) (leaf 66524279136309))) (.fork (.fork (.fork (leaf 4473219) (leaf 140203907735727)) (leaf 467537224469)) (.fork (leaf 57432909) (leaf 95118293082253))))) (.fork (.fork (.fork (.fork (.fork (leaf 657) (leaf 120406926254107)) (leaf 46574649350)) (.fork (.fork (leaf 53746059) (leaf 1049828770395719859609753681960)) (leaf 53332555702301))) (.fork (.fork (.fork (leaf 4432411) (leaf 138005018271867)) (leaf 457335431929)) (.fork (leaf 56515293) (leaf 85222285795459)))) (.fork (.fork (.fork (.fork (leaf 4309325) (leaf 131404458745903)) (leaf 437603017411)) (.fork (.fork (leaf 55056939) (leaf 1252872095844639916863203786938)) (leaf 70926084087873))) (.fork (.fork (.fork (leaf 4506029) (leaf 742796666782183246296282071052)) (leaf 476933612333)) (.fork (leaf 58219437) (leaf 99516876496949))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 106113677861009)) (leaf 38118957065)) (.fork (.fork (leaf 4555249) (leaf 841863304062557166928214392852)) (leaf 26941189365801))) (.fork (.fork (.fork (leaf 4407707) (leaf 134705544077493)) (leaf 444985893593)) (.fork (leaf 55614063) (leaf 70927023824959)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 124805778268291)) (leaf 51004375112)) (.fork (.fork (leaf 54335955) (leaf 1129071441495703231432567619656)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4456905) (leaf 139105067229307)) (leaf 464449839883)) (.fork (leaf 57105189) (leaf 94018647187587))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 117110136316053)) (leaf 44025258081)) (.fork (.fork (leaf 53401953) (leaf 1010224360840220446634527490072)) (leaf 53331750395921))) (.fork (.fork (.fork (leaf 4424165) (leaf 138001528610971)) (leaf 455724622579)) (.fork (leaf 56335047) (leaf 85218258296859)))) (.fork (.fork (.fork (.fork (leaf 4292941) (leaf 130303738880045)) (leaf 435857973953)) (.fork (.fork (leaf 54893079) (leaf 1242968575345848894931856703606)) (leaf 70925010280481))) (.fork (.fork (.fork (leaf 4489725) (leaf 673482905652448238364382052364)) (leaf 475322802985)) (.fork (leaf 58022805) (leaf 97318524526737)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 107211175518211)) (leaf 42414448713)) (.fork (.fork (leaf 52642485) (leaf 950815326183454880137596502080)) (leaf 40134925950981))) (.fork (.fork (.fork (leaf 4407803) (leaf 136905372803301)) (leaf 452637237995)) (.fork (leaf 55974555) (leaf 72022508003331)))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 125908377215173)) (leaf 53689057392)) (.fork (.fork (leaf 54663675) (leaf 1178586625400023222798062420060)) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4473289) (leaf 140204578693311)) (leaf 470758843163)) (.fork (leaf 57629541) (leaf 96211495673899))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 120409073868827)) (leaf 48051224604)) (.fork (.fork (leaf 53959077) (leaf 1079557465668652625655670014100)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4440533) (leaf 139104127590573)) (leaf 460020114175)) (.fork (leaf 56711925) (leaf 87421577420827)))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 132506789224649)) (leaf 441898509007)) (.fork (leaf 55237185) (leaf 70926889525345))) (.fork (.fork (.fork (leaf 4522489) (leaf 817101480593356629586108497930)) (leaf 11545476112387)) (.fork (leaf 58384685) (leaf 101716973658265))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 102814874558491)) (leaf 58384717)) (.fork (.fork (leaf 4538755) (leaf 822053845287203942044074016780)) (leaf 14844816416771))) (.fork (.fork (.fork (leaf 4358445) (leaf 132507191861423)) (leaf 442301211343)) (.fork (leaf 55417431) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 124801482776643)) (leaf 48856629288)) (.fork (.fork (leaf 54139323) (leaf 1084509830362490931464203714614)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4440573) (leaf 139104933028021)) (leaf 461496689413)) (.fork (leaf 56892171) (leaf 87421711769627))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 107213323526147)) (leaf 42817151055)) (.fork (.fork (leaf 53025075) (leaf 990405230067978467210733617168)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4424117) (leaf 136905775456473)) (leaf 453979579121)) (.fork (leaf 56138415) (leaf 80823433846787)))) (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 127008827564131)) (leaf 54494462076)) (.fork (.fork (leaf 54712833) (leaf 1223161534459014884902752075886)) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4489645) (leaf 140204578889951)) (leaf 472369652513)) (.fork (leaf 57809787) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 106114751783085)) (leaf 39729766433)) (.fork (.fork (leaf 5014110) (leaf 846815668756404478836625424406)) (leaf 31339772813353))) (.fork (.fork (.fork (leaf 4407755) (leaf 136903762026649)) (leaf 450892194535)) (.fork (leaf 55777923) (leaf 70927023825015)))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 124807791796355)) (leaf 51809779796)) (.fork (.fork (leaf 54483429) (leaf 1143928535577249675705230409806)) (leaf 66524279119913))) (.fork (.fork (.fork (leaf 4465183) (leaf 140202699579599)) (leaf 464852542219)) (.fork (leaf 57285435) (leaf 95117218521101))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 120406925860891)) (leaf 46440415236)) (.fork (.fork (leaf 53598585) (leaf 1015176725534081272640691126410)) (leaf 53332287348821))) (.fork (.fork (.fork (leaf 4424189) (leaf 138004481663099)) (leaf 457201197817)) (.fork (leaf 56498907) (leaf 85222151577731)))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 131403384971311)) (leaf 437468783299)) (.fork (.fork (leaf 55040553) (leaf 1247920940039705221736103870584)) (leaf 70925010329633))) (.fork (.fork (.fork (leaf 4506025) (leaf 732911281978543932467369525284)) (leaf 476799378221)) (.fork (leaf 58203051) (leaf 99516339658901))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 105015105675311)) (leaf 9328181252)) (.fork (.fork (leaf 4555235) (leaf 841863303177095435342177665044)) (leaf 26941189365777))) (.fork (.fork (.fork (leaf 4407703) (leaf 133606435217507)) (leaf 443912020691)) (.fork (leaf 55597677) (leaf 70927023808609)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 124805644050563)) (leaf 50601672770)) (.fork (.fork (leaf 54319569) (leaf 1129066605497276867736515969096)) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4456897) (leaf 139105067163771)) (leaf 463241732871)) (.fork (leaf 57088803) (leaf 89620063739907))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 114912858284177)) (leaf 43756789853)) (.fork (.fork (leaf 53385567) (leaf 1010214688548219814063071363096)) (leaf 53330676293661))) (.fork (.fork (.fork (leaf 4424157) (leaf 138001394393243)) (leaf 455590388467)) (.fork (leaf 56318661) (leaf 85218258280467)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 130303738617901)) (leaf 434515632827)) (.fork (.fork (leaf 54876693) (leaf 1228113899115955198964373258352)) (leaf 70925010214945))) (.fork (.fork (.fork (leaf 4489723) (leaf 653673446877058986333161201670)) (leaf 473980461859)) (.fork (leaf 58006419) (leaf 97318524280879)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 106115691372719)) (leaf 42280214599)) (.fork (.fork (leaf 5218508) (leaf 935920755438411884356153589818)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4407799) (leaf 136905372803273)) (leaf 452503003883)) (.fork (leaf 55958169) (leaf 72020360519683)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 125906229502117)) (leaf 53286355050)) (.fork (.fork (leaf 54548973) (leaf 1158785629363652716749034913876)) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4473269) (leaf 140204578660475)) (leaf 470624609051)) (.fork (leaf 57613155) (leaf 96211495673895))))) (.fork (.fork (.fork (.fork (.fork (leaf 7129) (leaf 120407194820635)) (leaf 47380054034)) (.fork (.fork (leaf 53942691) (leaf 1064700371882249584611865968782)) (leaf 56628003282983))) (.fork (.fork (.fork (leaf 4440501) (leaf 139103053717661)) (leaf 458812007165)) (.fork (leaf 56695539) (leaf 86322065858587)))) (.fork (.fork (.fork (.fork (leaf 4325755) (leaf 132505178595473)) (leaf 440690401997)) (.fork (leaf 55220799) (leaf 70926889394241))) (.fork (.fork (.fork (leaf 4522461) (leaf 812149115899509319876720771140)) (leaf 7147429601283)) (.fork (leaf 58384669) (leaf 100615985504407)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 103915459813421)) (leaf 58384727)) (.fork (.fork (leaf 4538837) (leaf 822053845287203943693542834188)) (leaf 22541129293829))) (.fork (.fork (.fork (leaf 4366867) (leaf 133605898084451)) (leaf 443643552467)) (.fork (leaf 55450203) (leaf 70927023611969)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 124801751244899)) (leaf 50064736314)) (.fork (.fork (leaf 54172095) (leaf 1109271653573455062324326301760)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4456857) (leaf 139105066770555)) (leaf 461765157637)) (.fork (leaf 56924943) (leaf 89618989211651))))) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 113811198713999)) (leaf 43219853397)) (.fork (.fork (leaf 53205321) (leaf 990414902064898750246649135120)) (leaf 46734412161093))) (.fork (.fork (.fork (leaf 4424133) (leaf 137997233119323)) (leaf 454248047345)) (.fork (leaf 56171187) (leaf 85214097530899)))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 129207851573347)) (leaf 432904823479)) (.fork (.fork (leaf 54843921) (leaf 1228113899115955196763739390064)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4489693) (leaf 734096635537178628)) (leaf 473711993635)) (.fork (leaf 57842559) (leaf 96218744217647)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 106115557138605)) (leaf 41206341687)) (.fork (.fork (leaf 5021748) (leaf 846815668756404478836625522758)) (leaf 35738356211759))) (.fork (.fork (.fork (leaf 4407779) (leaf 136904835670185)) (leaf 451160662759)) (.fork (leaf 55810695) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 124808194449539)) (leaf 52212482138)) (.fork (.fork (leaf 54516201) (leaf 1158785629363639204299945443412)) (leaf 66527500754985))) (.fork (.fork (.fork (leaf 4473241) (leaf 140204577906811)) (leaf 467671458581)) (.fork (leaf 57449295) (leaf 95118829920301))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 120406926319643)) (leaf 46843117578)) (.fork (.fork (leaf 53762445) (leaf 1049843277800734667185862017064)) (leaf 53332555767837))) (.fork (.fork (.fork (leaf 4440461) (leaf 138005018534011)) (leaf 458543538941)) (.fork (leaf 56531679) (leaf 86322064891931)))) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 132503030849709)) (leaf 440421933773)) (.fork (.fork (leaf 55073325) (leaf 1257824460501553204927940493436)) (leaf 70926620958785))) (.fork (.fork (.fork (leaf 4506097) (leaf 747749031476021552104815771662)) (leaf 478275953455)) (.fork (leaf 58383297) (leaf 99517413531813))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 106113677893785)) (leaf 38521659407)) (.fork (.fork (leaf 4563499) (leaf 841863304062557166928214507540)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4407727) (leaf 136901614280857)) (leaf 445120127705)) (.fork (leaf 55630449) (leaf 70927023824991)))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 124806046703747)) (leaf 51272843340)) (.fork (.fork (leaf 54352341) (leaf 1134023806189555049689116655690)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4456945) (leaf 140200551768223)) (leaf 464584073995)) (.fork (leaf 57252663) (leaf 95115071037483))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 118208171548823)) (leaf 44562194537)) (.fork (.fork (leaf 53565813) (leaf 1010224360840251973481186525208)) (leaf 53331750395977))) (.fork (.fork (.fork (leaf 4424177) (leaf 138003407855771)) (leaf 455858856691)) (.fork (leaf 56351433) (leaf 85221614641283)))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 130303739076653)) (leaf 435992208065)) (.fork (.fork (leaf 54909465) (leaf 1242968575382764907675556429942)) (leaf 70925010280529))) (.fork (.fork (.fork (leaf 4497955) (leaf 698225385127853240133640929290)) (leaf 475457037097)) (.fork (leaf 58039191) (leaf 97318524526761)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 107211712913411)) (leaf 42548682827)) (.fork (.fork (leaf 52822711) (leaf 955748349207967563039883952259)) (leaf 41233498071043))) (.fork (.fork (.fork (leaf 4424089) (leaf 136905641074869)) (leaf 452771472107)) (.fork (leaf 55990941) (leaf 76424849481731)))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 125909316427875)) (leaf 53823291506)) (.fork (.fork (leaf 54680061) (leaf 1193447346517305449837751713954)) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4473301) (leaf 140204578791547)) (leaf 470893077275)) (.fork (leaf 57645927) (leaf 96211495690287))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 121506572230797)) (leaf 48185458718)) (.fork (.fork (leaf 53975463) (leaf 1084492905179650891422031331382)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4440541) (leaf 139104396091565)) (leaf 460154348287)) (.fork (leaf 56728311) (leaf 87421577486363)))) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 132506789388489)) (leaf 442032743119)) (.fork (leaf 55253571) (leaf 70926889590881))) (.fork (.fork (.fork (leaf 4522493) (leaf 817101480593356630685620125706)) (leaf 14844279480323)) (.fork (leaf 58384687) (leaf 102814740209691))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xa941558249032a105420b8413082206742a281a5014a032c0d680b501a606d404e80bb017e030c167857503860b5c0e882dd03be0b8c174825d05de12fc13084c30a7a15dc216822b0ab9161600480150006003c01d82090b0a05d40b5816102ae05340a28281047e101421d824704ae0a6c0c182ab032a06740d281ad036a0b3c0e182d703a20b740ef82e903da07cc17a82f904c61394132458582fa060c1558195033a06940d681b50376070416a81cf05b6077417381eb0b0a095c1688595036e06140d782ad034e067c0cb45858012005401d84c909b6098c13282f905e5166600480150006003c01d84a9098a0dfc1be837b070a0e042cc84db087610f4132823f048e0be414081f3028a07b40a682e902ae077c0b082dd02d607440ba82d7053a070c0c281bd055a06dc0cb81af034e067a2ccc0150006003c0088017023600e401d820d046208240fa857d02320884088825705a206dc0d781a7033e065c15681850b2a05d40b5816102ae05340a28281047e1014123829b03060a941558249032a105420b8413082210640ce8545034a029407281ad058a02d407781b5011e027406b82cf0aea070c16b81d105ba077c17182e904ba07b417784d503e6098429d81f7078208142cc85308b2b002400a803b02fa0a740c18247055613640ca8265033a0be40d281f3035a07b40da82e9059e077c0e182dd03a20b5a2c4c009002a001c0098449088611041208287029a055c0b0816b02ea163c0c2818d032a06740d281ad036a162412f84870496160c2c681d3095216022c4c00b001200540038013088e110c006803b041207d40f782eb03c21624254837f06fa0dec1c283810b02074c0e681c70b2a096c259848b08ce11a412b824b0a3e1614081810f0215165600480150006003c0038013088a110c01d859509b610ec21e8265047e091c17c828103e60a240f6814f05d205640ef816305ba05b40e8817703960a7c0e28187037e063c0dc81970362067c0d481a7034206bc0cc81b7055e06f412581c308c20b5c12c4595801200540078007002600442228443002e046c01c803b041a08c410481f50afa0464110811104ae0b3c16981c3037206c40d481a103321654125846104b20b6416b81c503a20b4416e81b70592077c17181af058a0ba412e81a703da0bbc23b819f03e609840cb81f705f2123c0c7820504ca0a9c26c8249082e13442a380a501ca02d4077808d01ae14cc20885990a5e14c4216842f04a60954199850e8b3300c411484930a1e094a2cac00b000e004c0088445023600e4006803b046215f408c822102220ab41578197054e067c12481a7082a105c20981af036e0b440e281cb05b2074412c82dd08c2077c28f82e9011207b405a81f3014a0be42a384d104c916260038013088a111c221859303a6162412d859704b21184125858b0b2a16440e281d10395165e00480150006003c01d820905b207142cb84c9087610f4131823f048e0bd414081ed05120ba40a781df02b20b740b181d102da0b5c0bb81c3053e06f40c381b7031e06bc0cb81a7033d165e00480150022005c08d8033006a00e401d820d045a08c410481f50afa0464110811104ae0b3c16881c3036e0b5c0d781d1034e0b740cf81df05c6065c174818f03da0bbc0c382a703e60bd417c826309ca131c25c8265048e0e2c1c48387053e098412e824902ee123c2618477097e05b40b18159029e0a24140823f0822151406580e501a603bc05f80c301ae15dc115855d092610b42974595855a162c0cb8257033e0b440d381b7035d162600580070026110c006846708d2092c28f85890206043c0854593801200540038013088e00ec10481d905be077c12d82e9099607b417a82628b23002c0048015000e004c0088447006600d401c800d007608b4118820903ea15f408c846908c2096c28f82dd0112077c17180b505d202ac05880b303da0bbc0f982f505f2098c27284b9097a1304132857707160e24115855d04c20974249848f093a15c22c7c003001e05fc14e8177048e05b42028163047e0564140814f0511161e2be8119054a161c20a82488b17002400a8003001e00ec10484c9087610f4131823f048e0bd414081ed05120ba40a781df02b20b740b181d102da072c0bb81c5053e06fc0c381b9055e06c40cc81a9034116262c4858b04ad16360048015000e004c223803b04121334245858304c6096c0e982f505be07b40f381e08b17001c0098447007608240fa81ef05d607842c5848b0b06096c16f81d28b17002400a80070026118c01d82090abe161426581d304c6076417a81df03da0ba22c4c009002a001c0098463096e12cc2af4587802a003c0088039046215f408c8185054a0a741248247082e12b42a34585801200540038013088a118c12c855f05b212c40e2824705a20a740db8185035e0ab40d3819f032d160e0048015000e004c22284b7096a122412b824704b20a7416c8185038a0ab41688197036e067c0d781a68b03002400a80070026111c224803b03b2077c2c0825f09c2122c132825b05f20b7c0f981e103da079a2c0c009002a001c0098447007608240fa81ef05d20bac0f681e103e60b7c17c825b09be09922bfc0070026111c2218029043e13fc27e83230a0915f608a81128af7001c00984430882003427384e90af1) (ReplayFast.packedGroup 6 0x15f411081110af60e5c17d83190b0a16740f6843306be0d6c17481df05ba07442cf824b08aa115c23084210846096411d824105ae09cc2cc81c3026205340de827902ae06dc0b081af02d6069c0ba819f0b1e065c0c2818f031a061c0ca819d0572069415f824f035a06d40dd81c105aa073c16d81dd05c20b9c0f581f10b42099426c84e5048e098c14f82f302ee07dc0b6820302c6140c280815908d60d341128331029e0974128828908ee13541408569047e02bc21480b5012a15422d0c0010012005400780050022046c0168039007608c42be8221022215ec17d831905f20bdc179820304c6140c28084c708d60d34112833104ba094423b84830ad202bc05a808d012a14cc21485508b3f00040058003001e001c0098005002211142208017023600b401c8235046e08f408f8269024e0834118857d044204442bd839705f60c642c4814b02aa057c0b481730b22096416b81c3037a06dc0d781a7033e065c15681850b3e05d40b5816102ae05340a28599027e090413d844d089e0f2c099823b04ea09cc137813104f20a0411f8405048e0a6c0c182ab032a067415c81a5057e093c0d681b50376070416a81cf05b6077417082e703d607c42d0826505ee080c281850108d60d341128331065a0974128823908ee120c21483c50ad2149c086810f020916860008009002a0014008811b005a00e4118857d044204442bd82fb06321394267826305e607dc10185030a0211ac1a6822506620974128847709aa10a42b4853b015e02d40474589828616222cfc009002a00ec0be829d0306091c15584c709b206541318265033a0be40d282f3035a07ac0da82e7037607740e082db039e0b522c8c00100160024001800f000e004c0088441046a08dc11e811f04d2049c2be81190af60e5c234846108be116c120859103a2072c0e281bf037206c40d481a103320abc0c38599029a055c0b0816b02ea161c2c281ed05d216741af836106ba0d6c2cf829d0b1e091c13c8401026209cc11d459f8002002c00480150006003c0028011002e009408d802d0072003411a8237047a047c134803b041a08c42be8119044204442bd82fb0632061415382ad032e0ad40cf82bb034e0b0412781af036e0b2c0de81c30392073c16d81dd05c20b9c0f582ed03e2167c13182f303ee0be4101820704ca140c28084d908d60d341b7822506620cbc196824704ba0944126829f08ee135423f8177052e15940b680af021a058c05a810f02b202240488093012a04140a7851f0a9e0a241da83f1077e08fc1408279026204b41378239084e149c2a98551081a138c26e84d30436092412a83770a22145c1308351091e1504122459f8002002400a8007002600140088445023600b401a8039045a08c42be8119044204442bd82fb0632139425c84c1097a099417b82030a0614041a68225065e0974126847708fe159406780d3017e030406185610aee11742ae459d8002002c0048003000e004c22384490af60e5c277851b00fe021c04245858012005401d820903e60bd417c826309ca09922c3c009002a0e2c1c48387094e161c12b4599850e16222c8c00b001200540078011002e00cc01a8039007608341168231041207d42be811905ba16440ef83b3076a0fc417481ed05de07cc17a82f904c6139425c84c1097a09941c58261091e14f405d80db01a603bc06380e701da14b42bb8493045615722c4c0010016000c0078235046e08f408f8269024e04ac09782770af60e5c09e827f04f208fc09883bf04e608ea2c3c00b00120054007800700260044222811b007200ec118820903ea15f408c8221022205f40c182ab032a06740d281ad036a0b3c0e181c9039e0b6c2c382e903da0bbc17a826104c6123c26384b90986091c14e8185054e0ab412481970826067c0d381af036e0b440e281cb05b2074412c82dd08be116c2c884bd05c60ecc1f8825d0a7a127405d80d30196033c2a384750ad5161e0058003001e001c0098011088a046c006857d044204440ef82e105ba09740e8847703960b5c0e2825905a2118422f81b7035e069c0cf8197055a06142c3829d014a091c05a84010112147a2c5c0010016002400a8003001e001c0098445088208d411b823d023e09a4093803b041215ec1cb84c9086e10ec21e8263047608fc12382f504e607b409882e904f2077c2c5828105ba09040a281d108be053412c815705ae05840e1816b037a05d40db829d035e06140d382ad033e065a2bdc0010016002400a8003001e001c0098445088e1124221800d046a08dc11e803b041207d40f783a1046615ec08e8303064a0eac133826b025204b40988279027a050c0a5815502be05a40b9858908961134227845108be1194242842304b2096c12f824b05d6078416f81d305b207142cc858509ae0e2c1c483870b36132421d843d04c608fc12382f5050207b40a282e9029a077c0ab82dd02c207440b582d702ea070c14e81bd030a06dc15681af032e069c0cf459b8012005401d820904ae0b440db81af034e067c0cb82ad030a166c11f8281028a05340ab816102d605d40be829d0306091c15584c7032a098c0ce82f5034a07b40d682e9036a077c16782dd0386074416b459b802a000c0078011023600cc01a8039007608b4118820903ea15f408c822102221014123829b0306)) (q (ReplayFast.packedGroup 5 0x11042bd825f090e121412582410b3205340ab816102d605d42c084a9094e16322c0c009002a001c0098445088e11242218441007615ec12f84cd09c212d424384850912122c123824b0482096412d8599029a055c0b0816b02ea0a740c282ad032e067c0d381af036e06f40e182d703a20b740ef81e503d6160413281d305f2160c17984a504c515ee000800b00120054001800f000e004c2228447088608d411b823d023e09a4093803b041207d40f7857b072e0bec18c82eb03c2164c25484a507060e042c084ef03a600f403b81cd00ae01f40e3805100e615fc281824f0afa096c2c4825709b610dc21d843d04ca08ec11f824705f209cc0f9813103da09e4174828103be051416e814d03a2055c0e58161038a05ac0df817503720a740d881850352063415d8195032e0ae415681a7049606bc23081b704b206f416b81c28b1300040058003001e001c00984450886110411a8237047a047c13481270af60e5c16981b9036206a415d81970b120964230845f049609041568599030a05340ab816102d605d414e858f048e09e4200813104e608ea2c4c0010016001c0098443088208d411b823d023e09a4093857b072e0b640e282d1036e06bc0d382b9032a06340c2858904961084211823b048209cc2cc8131029a09e40ab858f02c205d40b545898002002c001800f046a08dc11e811f04d2049c2bd83970b12052c0aa815f02d205cc2ca82ab02ea060c0b5829b02c2091c0ab8401080a053411d823f028a09cc1408279026115f60048015000e004c22284430b12052c0aa815f02d205cc25984b108ce11a412b82470496096414d82d90306071415582d1032a06dc15c81af034d164e0048015000e004c22284470886110401d859303a607340e3857d04b6132c26f84b30962119c232846904c6091c125824104b2166416c814d038a055c0b0816b02ea0a740c282ad032e067c0d381af036e06f416881c304ae0b5c25381d104ca075c17c81dd05e607ac173457d8002002c0048015000e004c2228443088208d411b823d023e09a4093857b072e16240a5815502be05a40b9857d09ae0e2c1c48387094e165c125858b0b22095c12c82d305b206e40e281b1035206840cc82af0b0e05d40b5816102ae05342cc82410896114423284850796166c11d8279026209ca2cbc0010016001c0098445088208d411b823d023e09a4093857b072e1184210842304b208ec12082730b3204c40a6827902ae05840b581750b1e06142cb818d036a06540d681a5033915f6000800b00120054001800f000e004c0028011088a110c220811b005a00e411a8237047a047c13481270462) (ReplayFast.packedGroup 0 0x9002a001c00984490886)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x1000000000001200044200000082000000000400800051000640 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000001200044200000082000000000400800051000640 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x6242c5837b0b3e07b42cd824b0b4209042c982ad030a161411d8273026209e42c4813c8b27000c00783a9032e067c15d81a7049e06bc0db81bd038607240e785a304ae0b440e281cb0b2607422d1c009002a001c0098447089200ec26484db096e12cc131826504be096c17c82db05e607740f582e68b4300040058009002a000c007800700260e541cc83a9088a111c224800d046608d411e811d04ce048c093803b08be119424283cb0b22096412d825f0476070c139813104f204f40a1814b02aa057c0b481730b02060c1558195033a06940d681b503760b3c0e0825705aa132426d81cf04c6099416d82f903ba0bcc0f582e68b3f002400a803b041207cc17a82f904c61394132458b8002002c001800f072a0e641cd839d075200341198235047a04741338123024e162c2cd824b055e061c2cf8585047609cc0988279027a050c0a5815502be05a40b9858103060aac0ca819d034a06b40da8589048216440e182cf04ae10ec21e823f048e0a0414e814502ea05340b5816102ad16262c4828702ea05340b5816102ad167e000800b0006003c008839b075215ec08c8185054e0ab41248197082e067c15d81a7049e06bc0db81bd03861644120859d086e095c16881c50396164c0e8459d8002002c00a800f072a0e6408d8039001a08cc11a823d023a099c0918127046215ec11081110476147c1398089026202d413c80a50a8e12b420c8247047e0a7c1408177051205b40a7816302b1166e000800b0006003c0038013072a0e641cd83a9088a111c224800d046608d411e811d04ce048c093846108ce121c210842304b2096c12f823b04820ba413981df02620b7413c81d1027a0b5c14381c3029a06f40ab81b702c206bc0b581a702ea067c2c48197030a063c0c68187032a06740d281ad036a0b3c12b843b087a08fc1238281053e0a240bb814f02da058c0ac458b8002002c00480150006003c002839507320e6c1ce83a9001a08cc11a823d023a099c0918127007608240fa857b022e07b417781f305ea07dc17c81fd0406099426d84d909ca095c123826305420dfc1c1838106c605e4130816f092205940ad81510b32162c1258421084615f411d8241038a09cc1688131036e09e40d7813d034e0a1c0cf814d02ae05840b581750b1206140c6819505660ae4126858d049d162e000800b00060e541cc839b05fe0c7c0068233046a08f408e82670246049c1578587049e1634283824d065a0ad415681850b0a0a7411d858b02ea09cc211816b026209040b0827902ae04f40a682868b330004001800505fe0c242bd811706220c3427a45878002002c0038013072a0e641cd8445001a08cc11a823d023a099c09181270b2e074c15d8197055a06142c2829d047605d4139816b0262058413c8157027a05340a18287029609040aa845f02be09640b482d902e6071414d82d1030606dc15581af032a069c15c4597801200540ec81df0b2e12a42c781e10b0d165e0048015000e004c2238449007608242cb825f099a122c131825b05ea0b7c0f681e703c1165e0048015000e004c223803b041207d40f782eb05d207840f682df05ea096c26582628b2b00442bd8119082e005c01c820d0462151429580e501de035a2c9c009002a001c0098445088e112401d820903ea163c0f0858703a615fc16c81b904b206c423484890352096c12f81a105ba0ad40ef82e903da0bbc0f982f503ee0be4101826509ca098c1bf8383070209842c684910499162e000800b00220e541cc839b007200341198235047a04741338123024e00ec118820903ea15ec08c823b04e604c413c813d0286052c0aa815f02d205cc2c08583055a065c15a819f049a069c24881af04c206dc17781bd03861644120851f050e0a2c044814d016a055c052816102d605d42c482a70492105c2c585448b23001c0098445088e112422f8465090a096412d825f05ae0ba40e881df05b9160e0058003001e004c00880170072003410682310af604640c282a502fe09240bb841702da058c0ac814f028e162c2a280a501ca02d4077808901b2147c2c1844b089a055c29a8161048605ac1488175028a0a741408247080a08fa2c3c0070026111c0ec82df03be161c12d458f801200540038013089200ec10481f503de079c17581ed04be07cc27082f904c91636000800305fe0c7c19785068b1700040058395001a08cc11a823d023a099c091840d082208e411f826f050609d413d81328b13000c007817f053a05dc123816d080a058c11f81590502053c1444587801200540038013089200ec26f848b04ca097c17c82e903e607b22c2c0010016000c0078395073600341198235047a04741338123024e04ac0978277077e10041e5823f048e090413f829d050e05d40a6816b02c2055a2c1c0010016004c1ca8399002e00341198235047a04741338123024e083411d851f04e6112c22681310a6a09e4121813d051e050a2bfc1bf038a072c2bf81d08b03000c007817d053605d4123816b080a058411f8157050205340a2457f80120054001800f000e004c1d48445088e112401d81cd05b2071c12c82d308d2122412b825b04be136c16e826503be0be417481f303d915f60038013088a111c224803b041207d40f7846108ce121c12c825b04be0b6417581d303c20b7a2bdc1150225) (ReplayFast.packedGroup 6 0x800b0006003c1ca8399073a0ea40068233046a08f408e82670246049c2bd85ad03da166c2c9824b038a163c13c813104e608ec21b858504ae061416882ad036e065c0d781a7033d163e000800b0006003c1cd839d0752163c2bd83870b5a07b42cd8593049607142d08241027a16240c2818d055a06540cb819d033e06940d381ad035e06d40db858d05a2070c12b81c90b46073a2bdc0010016002400a8007002600441ca839907360e742228463002e046c01c800d046608d411e811d04ce048c093803b041a08c410481f50af6046411081110b2e074c2bf81b9036206a40d081990b1e161c11d8273026209e409e8143029605540af816902e616040c1859d0b12090422f84850846096412582d9055607140ca85a9033a06dc0d281af035a069c0da819f0b1a065c0e182ad0b220a940f682ef04920bd42cf8415082e104c13184d707160e4c2d384c704c2091c261829d02ea05ac0b08157029a0514140823f0822151405280e5016a03bc04d80d701c214c42b9842f07f615b22cec0010016002400a8003001e001c009801107360ea422284470892118c00b811b007200ec1068231041207d40f7857b02320884088858f030a06340ca819d034a06b40da859d08c2119c24384230afa166c12c825b04be09040e281ed05de0bac17a859f04c6135c1c583890726132426384b904c2095c123848f09860b3c16881c3036e0b5c0d782c503a2069c16e819f05720b8c0cb82b3049e09740c785ab08ee061c153829f049205dc0b6816302b2053c1448281047e10442a280a501ca02d4077809b01ae03842988573085e0fec2b6459d8002002c0038013073a11142bd81190b2e074c2bf81b9036206a40d081990b1e092c15782ad054e065c124819f082a069c0d781b70b3a117c2d4825905b207122cec00100160e6c2ce82408b0f00040058003001e0014008839507360e7417f83010752007408d800d046608d411e811d04ce048c2bd8119044204442bf81b9036206a40d0819907660ed41df8401086e0f2c2108585047e091c12b8241049606142c382af055a093c0c382a7032e0a7c124819f02ee105420981a702da16540d78163042610340db815905a2053c0e282890b260a040f6827903e604c40fb812d03f209bc11c830b065a13b22c7c0010016002400a8003001e001c009800500220e741d48445002e046c01c820d046215ec08b8119044204442cb81d30afe06e40d881a90342066425484c506fe0df41bd838307020d8c2c7859907660ed420084370842161412b824b030a0abc15682a7032e09240cf8415082e104c0d3858b035e14b40db809f01ae0b4405a80ef038a027407282d90a8e09642688469091215d22ccc00100160e541cc839b073a00341198235047a04741338123024e15ec08c857f037206c40d481a1033208ec139813104f204f40a1814b02aa057c0b481730b02060c2cc859b04960aac1578195033a06940d681b50b1a070c2c882410b121674153841504911636001800f075206f416781b704ae06bc21d843d034e08fc123819f0502065c0a282ad029a06140ab829d02c205d40b545998002002c00480150006003c003801300220e7417f831f07521114223811b007608240fa857b02320884088859703a615fc0dc81b1035207b417781f304c207dc17c848f03fa080c132859909be136c26c825b04ae091c2c6845f0846096412582d90b0e071412782d10a0e06dc19681af034e067c0cb82ad054a160c20982488b1b00040058003000e004c008839b05fe0c7c2228017023600b401c820d046215ec1108111048216240c2818d032a06740d281ad036a0b3c0e1859d08a61154230857d04b2071416b82d103a206dc16e81af05c6069c12e819f057211dc26a82b3049e162c2c68507049a089424d854b0ace037407780e88b3b00040058011073a046c2bd8221022215fc0dc81b1035206840cc824b0b3a0abc20982a7049115fe00480150b2e074c2bf84a90b4916b61c3837b0b3d169e000800b0006003c0038013072a0e641ce83a9088a00341198235047a04741338123024e165c0e9823b04e604c413c813d0286052c0aa815f02d205cc2c081830b4e117c211825904960b6415581c5032a06740d281ad036a16a40db81af058a069c0cf82b9032e0acc12782ad030a16ac2c881c3059e095c21d843d047e091c140829d028a05d40a6816b02c2055a2d5c00100060bfc18f803b041207d40f682ef03e609840fb84930922080c129824d06720cbc19385008b53002400a8003001e0ea401d8209037a0b440e182570b2213240f682f504c5169e000800b00120054001800f07360bfc18f83a9007608240fa82410b1206140c68195033a06942ce857d0b3607140f682ef03e60bd413081f704c6124c24882030992095c16881b7035e0b140d38253033e0ae4159824f049a0ce419783270a011676000800b073a092c157859c8b4b002400a8003001e0ea401d82090b2e074c0e681c7037e0b4c0e282570b2613240f682f504c51676008857b0232061c1538249082e16722c9c0070026111422384490b2e074c0e582d903a20964234848904b6097c16e82e903bd162e000800b072a0e641cd839d001a08cc11a823d023a099c09181270b2e074c2bf81b9036206a40d081990322))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x1000000000001200044200000082000000000400800051000a40 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000001200044200000082000000000400800051000a40 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (ReplayFast.packedGroup 6 0x2002c00480150006003c00380130022110c22083a30792107c1de83ff086a005c08d8039041608d411e823f0482091c125811f0242049401d820d04620e5c104823b03ea09c4097827704fe0a1c0a6815702c205ac0ba829d030a0ab40cb819f034e06bc0db857b02320884088857f037206c40d481a103320ad41578187053e05dc0b6816302b20a442c583070636090c12683f707de0ff42c685870716129c12b82d1038a16040ef858303da0bbc17a826104c6130c24884970ae214dc07e810101e5161e000800b00120054001800f000e004c2238449088611041d183c9083e0ef41ff8435041608d411e823f0482091c125811f024204941cb82fb063208ec138812f04ee09fc143814d02ae05840b58175053a06141568197033e069c0d781b7037a070c0e481cf0b0e07a42bf81b9036206a415d824f0b160cb42c6857d03da160c0ef85810b12071412f82d104ae0d7c1ad8501040607dc2c2826505ee07c417881eb04c60b9c26581dd05b6096a2c6c0010016002400a8003001e001c009844308820e8c1e4841f077a0ffc1058235047a08fc12082470496047c0908125072e0bec18c823b04e204bc13b827f050e05340ab816102d605d414e8185055a065c2bf81b9036206a415d824f0b160cb42528383070213bc282803d00ae01422c5c0010016000c007800700260044221844107460f2420f83bd07fe046c1058235047a08fc12082470496047c0908125072e08ec138812f04ee09fc143814d02ae05840b58175053a15ec11081110afe06e40d881a9034206641578187054e0a7c0bb816d02c605640a78289050209e4098827304da162c11c837b07da16322bfc03b041206fc0e2858103be160c0f681f305ea0be42bf458b8002002c00480150006003c0038013002211142238449088611041d183c9083e0ef41ff811b041608d411e823f0482091c125811f0242049401d8397047609c4097827704fe0a1c0a6815702c205ac0ba829d030a0ab40cb819f034e06bc0db81bd038615ec08c82210222068415d8199049e0abc0c382a7053e05dc0b6816302b2053c144828104f204c4139826d04720fb42c683870afa07b42c181df0b16162422d825f04b20b5c0e881d705ba077412d82e70996137c0f5826304ca0be4179458d8016003c00883af0762005c01c820d046215ec08c8249082a105c20685230a8a03c408080f88b1700040058009002a000c0078007002611142238449088611041d183c9083e0ef41ff8435041608d411e823f0482091c125811f0242049401d8397047609c4097827704fe0a1c0a6815702c205ac0ba829d030a0ab40cb819f034e06bc0db81bd0386077c2c081c505a2095c1af84a706b6162412f858b04b6132c26f846904c6099412c82f905ae0bcc0e881eb03ae0b9c0ee458b8002002c001800f000e004c0028011088a110c22083a30792107c1d783b1077a0ffc00b811b005a00e41058235047a08fc12082470496047c090812500760834118839705f60c6411d8271025e09dc13f8287029a055c0b0816b02ea0a740c282ad032e067c0d381af036e06f40e181c9039e15ec110811105b60b740ee82e103a20b9c16b81eb04b207c42c581f705f2080c13285030a0211ac1a6822504ba149426a81050ad2043c086458b8002002c0078011075e0ec41e68017005a082c10682fb063215ec08c858505e6099413182f7097212f410185390a0202e411280d3018a14922c4c0010016000c007800700261114223844308820e8c1e4841f077a0ffc1058235047a08fc12082470496047c0908125072e08ec138812f04ee09fc143814d02ae05840b58175053a06141568197033e069c0d781b7037a070c244848b04b2096c16b82dd03a1161e000800b0006003c0038013088e1124221844107460f2420f83bd07fe082c11a823d047e0904123824b023e04840928397047609c4097827704fe0a1c0a6815702c205ac0ba829d030a0ab40cb819f034e06bc0db81bd038607240e781d503b6078c17281dd04be0b6c245825a8b0b00040058009002a000c00780070026111c224844308820e8c1e4841f077a0ffc1058235047a08fc12082470496047c0908125072e08ec138812f04ee09fc143814d02ae05840b58175053a06141568197033e069c0d781b7037a070c0e481cf09c2137c272825f04b6098c16d82f303ba07ac173457f80120054001800f000e004c2238449086a00ec10481f503de15fc2be8263094e1334265825704be096c16982eb038e07840e682df03a515fe00480150006003c0038013088e112421a803b041207d40f784a9094a099412b84e109be0b4c12f825b038e0bac0e681e105be074a2c1c0010016002400a8003001e001c0098449088611041d183c9083e0ef41ff8435041608d411e823f0482091c125811f024204941cb823b04e204bc13b827f050e05340ab816102d605d414e8185055a065c0cf81a7035e06dc174858304be071426682d104ae1294253857f04c5160e0038013088a111c22481e705d2078412f84890916096412d82d905be074a2c0c1d903a6001c0098445088e072c16c81d104b20b74234825a8aff002400a80070026112401d81e505d207ac12f82f309c20be4132457d8012005401d820903e60bd417c826309ca09922bdc1150225)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x1000000000001200084200000082000000000400000050000640 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000001200084200000082000000000400000050000640 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x839f0015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x80000000000000000000000000000000800 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000000000000000000000000000800 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x3e4291810101e11606000800b0006003c0038013000a0e941d684470af60bec17e83190afa045c18a8593084a13c4024807900ae01f402180750b021414281833109fd1606005800f000a004400b820d0af615f408c8593075e0ec41e6846b079e0f442c080cb01f2034c08080b901e214e41fb8243060e08e420685228b0300040058003001e001c00983a5075a111c08d8039046215ec17d83190afa08840888593084a16042a2841b081a091411c833d065a15fc280832109fd164e000800b0006003c0038013000a00441d283ad088e0074014811b046a0904125811f0af60bec17e83190afa045c08c8221062a044411b8269024e04ac09781350b260ecc1da83f1077e100421b823f048e095c13e8285029605540af816902e60a6c0c182ab032a160c2cb85950b0a06dc0d781a7033e0ae40cb824f055a0cd40c282a50b120a7412483d102ea105420b84130b0e10340b5821302c213c40ab804900b601e40a6805700d201f4143804300be01d413f8137026204b41378239065a13b42808321043e13fa2cac009002a001c00980050022118c00b8033006a00e401d820d045a08c410481f50afa04640f682ef05ea162c131838b099a132c25c8261091e130c2ca853d08b611bc2af8097016a027c05580b30a5a15dc249822b0ab9165600b8035041a08b405180bb01b6042405a80d301de043c04b80c701ce03b4083852d0b1e1644249855c8b0700040048015000a004400e811b049600ec10481f50af60bec17e857d022e04641108315022212a41bf837b06ca0e0c2c481a7035e06dc2c281ed05de07cc13081f70b32123c0fd819709e20ab410982a50492105c20985868b0b079c2c281e10b06074a2c4c001000a004400e811b0482092c2bd82fb05fa0c642be81170232088418a8111033e0ae40cb824f055a0614152829d049205d420a8417082605ac0b08157029a0a1c13f8137026204b4137858704261034278823900f20cb403e80750a09161e00b8039041a08c4295854501ae03bc0724585800e004c22382d10b0a07142c3825a8b2700040058009002a000c0078007002600441d383ad088a111c224846300720034120824b046215ec18c857d023208ec28f82730112040c09880b5021e04dc04f80a5014e02a405580ad016202cc085813b050a052c0aa815f02d205cc2c98183055606542c484a906fe0df41bd8365070616541568197033e069c0d781b7037a070c0e481cf0b3207cc0f681e703c2160c0e9858504b60b6c2c381dd038a0b4412b84b704be157c17482e708b60b84176825d04c21274240848f094215c42b08493092215222ccc00100120054001800f000e004c00283ad088e112401d820903ea07bc2bd82fb05fa0c642be8117062a07dc17c81fb0406099427884e109be136c1b5825f04b6095c28282eb049e078415d82df0352074c0d881cd0372071c16945898002002400a8005002e007401a824b00760834116820903ea15ec17d82fd0afa045c08c83150b2e16541568197033e069c0d781b70b1207b417781f305ea162c0fb8263071607ec26485910b1e0984278855d091e084c21684930a5d16260f3858903c2160c0e94595830a0a942ca459786d20e1c2c64595802a003c08d82410afa04641108111049210542c084ad0832091c11f829d04fe05d4143816b029a05840ab45898002002400a8003001e001c0098011075a1114223844908c600e4006803b046208242bd83190afa04640de85850b12070c12d838b071207242c381cf038a0b6c16881dd04ae132425b826304be157c17a82e905ce116c17082ed04ba098424e8481091e12842b88561092612442a445938006003c120817d053605d4123816b080a058411f815704fe0534143459180120054001800f000e004c1d684470892118c019803b041215f408c822b066e0cd412782b9034e06bc0db81bd038607240e7858f03ce07842c181d30b0a096c16d858703ba07140df82d10372095c16384c9096e12bc129826304be157c216848d0ab20bd4173849305da09822c7c009002a001c009801108c600e401d8231041207d42be811903da0bbc17a826104c6133426584b90986157c25e85768b1b00040048003001e001c0098005075a111c224857b05f60bf42be8117062a146c2c5804503da015c0f3804903c213c42c1833503a6093c2c482b9036e06bc0d345898006003c0038013075a111c0de85850386096c0e48587039e071416d82d103ba162412b458b8012005401d820903e60bd417c826309ca09922c4c009002a001c00984490076132426d84b704c6099412f82f905ce0bcc0f54587800e004c222844903960b640e8825905ba12240ef82e904bd161600480150006003c0038013075a1114259846904ae096416882d90389160e0038013088e11240ec82df03be096c174848b04bd1606008811b007208c42be81190442044420b84130a8d15fe0048003001e001c00983ad088e11242bf8057007e011427b83910a3515fe00080090006003c0038013000a00441d68445088e11242bd82fb05fa15f408b8315061e0124026805309e213d419a846b0afe146427b838900c2146c034805c8aff0024001800f000e004c1d68445088e11241c8834f0a361464022805700a515f608a81128af7000c00783a7074a003410583a10af1) (ReplayFast.packedGroup 4 0x16140db457f8002002c001800f00220e9c08d82350482047c09081250afa08840888593077a0ffc1d1823f048e08ec138812f026a09f4142814b02aa057c0b481730536165c1bd8185054a0a741248175082605ac2bf816104da055c139814d02620a1c13f81368b2f00040058009002a000c0078007002600441d383ad088a111c224811b006a00e411a82410496047c0908125007608b4118820903ea07bc2be8119044204442c983af079a0ef41ff8435074608fc1238257047609c4097813504fa0a140a5815502be05a40b9829b03060aac0ca85970b1a069c0d781b705a216140e281ed05de072c17a858b03a2098c1c58389099a132c25c826104be096c24784c305d60b740f082e305be09740e98477097e0b6412c845b093a14e405080b901c603d405a80d301de040404b80d101be03ec07f85910b1e15c4249855c8b1b000400580090006003c00883a7023608d4120824b023e0484092857d023208840888593077a0ffc1d1823f048e08ec138812f026a09f4142814b02aa057c0b481730536060c1558195033e0ae40cb824f055a0cd40c282a5053a09240ba8295082a105c209816b02c2055c0a6828f050e09fc09b813104e609b42bf858d071a16022bfc00b001e005c00e8039041a08c42c983af0762084c19485450472)) (q (ReplayFast.packedGroup 2 0x4d413e8285029605540af816902e60a6c0c182ab032a165c1bd8365070616640cb82ad054a092420a84170afe13c4024807903f6015c03e81f7008601d40f981ed0b0a06dc0d781a70572093c2828503066213fa2ccc009002a000c00783ad0b2610d412b859709520d941c1819f0b32069c0f981af03da) (q (ReplayFast.packedGroup 1 0x1400883a7074a0eb422382350482092c08f8121024a15ec17d82fd063215f408b8119062a164c21283bd07fe10d41d1823f048e095c11d8271025e) (ReplayFast.packedGroup 0 0x800b0012000c00780070026))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x1004000000041200004200000082000000040400800461000240 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1004000000041200004200000082000000040400800461000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x384410025)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x80000000000000000800000000 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000000000000800000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xa4c2c2809102d214740af834b02aa13cc0a583130286091413f841b0a7e0fec11f45918002000c00780070026001400883a7074a0eb42238017004e00a401c84e7041a08c417d83190b12141428083d1069a087c27f851d0b0a13ac10e833f06b213ea2c2c003001e00141d383a5003e139c2bd8117061e0cec10a835306ae13ca2c7c009002a000c007800700260eb422284470892117c23284850496096412d825f0076161c0c082a90326066c0d181ab0366162426384d9087a098c132825705f20b3417981c103d60b5417381cf03ba0b6a2c4c00100120054001800f000e004c00283a7074a0eb422284470892117c2328485003a139c125825904b6097c01d82fb05fa0c642bd8117062a161c0c082a90326066c0d181ab036612a4262837d06f60d941c1858909e20dac10983290b1a06dc0d781a7033e065c156858f09b210f4132825705f20b340f981c103da0b5417481cf03be0b6c16e81dd03a20b9c16b81eb038607c416782f7036a080c0d68505034a0adc127458f8002002c00a8003001e001c0098011074e0e941d68445088e11241e483cb089a113c22f8465090a046c01c84e7046a08dc11d824b04b2096c12f811f04d2049c1398131026e08c417d83190af6046411081110b0e060415481930336068c0d581b3048e163c1278505040607dc0f981ed05d2077c16e81d105ae070c2c281b5035a06940ce81950556060c151829b049205cc20a8417082605a42a2815f014a055405a814b011e02740a1813d04fe04e411f8133083210ec13a82570aea09bc166823903820f8c16a853b039e135416d82e104b9163e000800b002a000c0078007002600441d383a5075a1114223844907920f2c226844f08be1194242811b007208d411b823b0496096412d825f023e09a40938273026204dc01d8231041207d40f782eb0af6046411081110b0e06041548193056e0ae42bf81a5032a09240d682ab082a105c20981b50306151414d80a502e602d40b4808f013a057c0aa814b028604f413f8139047e04cc20c843b04ea095c2ba826f059e08e40e183e305ae14ec0e884d505ba0b8c12e458d80120054001800f000e004c1d68445088e112422f8465090a096412d825f007608240fa81ef05d6078416f81d305b207140de82d10386095c16b84db03a2099416e82f903be07cc0f682e88b1700040058003001e004c00883a7074a0f241e5844b089a005c01c8235046e08ec08f8269024e09cc09881370276050410682310af604642c38183054605f41248175082a105c0b5854502c203940ab80ef01b214d4121828d051e05540a1815f04fe05a411f8173080a0a6c12345898002000c007800700260e9c1d283ad088a111c224845f08ca121401484e70496096412d825f05f60c642c381810552064c024807903f6015c03e81f7008601d40f981ed05d2077c16e81d105ae070c2c281b5035a069415b824f0a0a140c198821f09fd161e000800b0006003c1d383a507920f2c11a82370476047c134812704e604c409b813b028205240a9815d02ce05c40bd829902e6091c0b4840502be08fc0aa827f0296050a2c2c009002a000c007800700260eb422284470892117c232848504b2096c12f81bb059e070412b82d509b6073c13282db05ee07740f881eb05cd1606000800b0006003c0038013074e0e94222844708920f241e5844b089a117c2328485002e046c01c8235046e08ec125825904b6097c08f8269024e09cc0988137027605040a4815302ba059c0b8803b041a08c410481f503de0bac0f082df03a60b640e281bf037206c40d4857b0232088408882bb0afa160c0cb8247055a0a642bf818504920a7420a81750b0205ac20c8161047e055c13f814d028605141478281048604e429a813301b209d4077826f01ca08e420685448b0700040058009002a000c007800700260e9c1d283ad088a111c22483c90796117c2328485046a08dc11d824b04b2096c12f811f04d2049c1398131026e00ec10484c7087a10141318257047e0bd413f81ed02860ba40a581df02aa0b740af81d102d20b5c0b981c302f60b3c0c081b5055206b40c981a5056d1606000800b0006003c003801300220e9c1d283ad088a111c22483c90796112c226845f08ca121400b811b007208d411b823b0496096412d825f023e09a40938273026204dc09d81410292054c0ae816702e200ec1068231041207d40f782eb03c20b7c0e982d9038a15ec110811105320a740ba816b02c2055c2bf82490826151c07280ef01b214d4121828d051e05540a1815f04fe05a411f817308760a6c12b818305a20aac0db8195035e069c15c457f8002002c001800f000e004c1d383a5075a1114223844907920f2c22f8465090a08d411b823b0496096412d825f023e09a40938273026204dc01d820903ea07bc17581e105be074c16c81c505460a94155829b032a05cc15c8169034e057c0d78155036e052c168814304ae09fc21d823e8afb000400580150006003c003801300220e9c1d28445088e11241e483cb08be11942428235046e08ec125825904b6097c08f8269024e09cc0988137027605040a4815302ba059c0b8803b041215ec08c84ab082e12e4123824904c60a6415182f5055607b40ca82e90572077c0d382dd035e07440db82d7038606f22bdc1150225) (ReplayFast.packedGroup 5 0x26407883e30a4e14ec23c842b0ac5163e000800b00120054001800f000e004c0028011074e0e94222844708920f241e5844b089a117c2328485002e007408d803909ce08d411b823b0496096412d825f023e09a40938273026204dc01d820d04620bec17e8319041215ec08b811904420c5408885890b1a0e241c3857d099210ec21e8263047e091c17a827f03da050c174814b03be055416e815f03a205a416b817303860a6c0de8183036e0aac0d78195034e06740cf82b9034a065c159824f035a0ab40da8185054a06ec14e8249038205d420a841708260b540b581cf02c20b6c0ab81dd05c2053414782e704ba05140f5828105e604e40fb813303f607fc101827509e209bc1b58213065214142a28239079e0f4407280f901de040406c80f10afe14d4121457f8012000c00783a7074a005c00c84e7041a16341b3838d06760c7427b824d041e11e4293457d8002002c00480150006003c0038013074e0e941d68445088e11241e483cb08be11942428033046a08dc11d824b04b2096c12f811f04d2049c1398131026e00ec10481f503de0bac0f082df03a60b640e281bf037206c40d4857b0232161c0c082a9032616242c6838704560cdc19a824f05760adc2c1857d032e069412382ad035a15fc0da8249082a163c12b84c90876098c11f82f504fe07b40a182e90296077c0aa82dd02be07440b482d702e6070c14d81bd030606dc15581af032a069c15c458f8016001c0098011088a111c224844b08a2117c23284850072096412d825f007608c410481f503de0bac0f082df03a60b640e2857b023216242c6838b07120b4416781b703860b1416b825303a210b416e81df05c60ba412e81ed05de0bd41308263098612fc29e857701b603bc076458d8002002c00480150006003c0038013074e0e941d68445088e11241e483cb08be11942428235046e08ec125825904b6097c08f8269024e09cc0988137007608242c381810552064c2c4858d0a3606dc022807b035e015c03e81a7008e0124025804f00a20154039819f032e0ab42c782470b220cd412782b7057206940ca81ad055606d40c1829b02e605a40af81550296050c13f823f0876095c16781c305ae074416e81df05d207b40f982f505f2098c27282648b2300040058003001e004c0028011074e0e941e483cb089a114400e801f023600e42738235046e08ec125811f04d2049c1398131026e04ec0a0814902a605740b3823105f60bf42bd81170232088418a830f0222161c2c484f106560db41b582130652164412782b90afe15f40ca824905561054209854503061604052829b06760c3410a80b502e6)) (q (ReplayFast.packedGroup 4 0x151406580f901a6040405b80b901e214e42bf85208b0300040058003001e001c009800500220e9c1d283ad088a111c22483c90796112c226845f08ca121400b801d023600e42738235046e08ec125825904b6097c08f8269024e09cc09881370276050401d820d04620bec17e8319041207d40f782eb03c20b7c0e982d9038a15ec08b811904420c5408885870b1216341c58389070e15f42c7825705a206dc0d781a7033e065c1568591033a06940d681b5059e070c16b81d105ba077c17182e904ba07b4177847703e60bd413081f704c6123c26181fb03fe080c25c84bf09e20dac10983290a0a0f3c1e8858101a6031406480cb0a8a092415182a505560a6c159817302d2057c0aa814b051a050c09e8139026609d413782390afe14d412145818016004c2258451006a00e411682310af604642c4857d0b1e02ec05f80c30a7a15dc216855c8b2300040058009002a000c0078007002600441d383a508c60f241e5844d089e119400b811b0072139c11a82370476092c08f8269024e09cc0988137041a08c42bd8119044204442c381810552163426b838706ce065415882ab03060a8c14d824902e6105420b841302d2057c0aa814b028604f413f8139047e04cc208841904ea15142c5826f014a03e418e8307016a04041268239011e) (q (ReplayFast.packedGroup 3 0xb7c0e982d9038a16242c7825705a206dc0d781a70af6093c2c182b90b22091a2bdc0010016002400a8003001e001c009800500220e9c1d283ad088a111c22483c90896113c22f8465090a007408d8039001a139c125825904b6097c01d823105f60bf418c82090af6045c08c8221062a04442c381810552064c0cd81a3035606cc2c4858d07160e241c3857d0b1e095c16681c105aa073c16d81dd05ce07ac2c082470956131c13182f505e607b417681f705d209840fd81ff0406077c170848f09e20b7412e836b04260ca40e884770a0a0b5c23583cf07a2070c16781b5035a06940ce819505620aac151858b0492) (ReplayFast.packedGroup 1 0xc007800700260eb422284470892117c232848504b2096c12f803b041207d40f782eb03c2))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x1004000000081200004200000082000000040400800061000240 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1004000000081200004200000082000000040400800061000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x83c70015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x80000000000000000000000000000000800000000 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000000000000000000000000000800000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x384430025)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x80000000080000000000000000 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000000080000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xa1c13f458b8002002c00480150006003c0038013074e0e9422284470892110420f8421084611842338487046a08dc11d824104b2096c12f811f04d2049c1398131026e132421d843d04c608fc12382f304fe07ac14382e7029a07740ab82db02c2073c0b582d502ea070414e81bb030a06d40c681ad032a06940ce457d8002002c00480150006003c003801300220e9c1d28445088e1124220841f0842108c2308467090e005c00e811b007208d411b823b0482096412d825f023e09a40938273026204dc01d820d046208242bd81190442044410983290b0e06340ca819d034a06b40da81bb03820b540e782db03ba0b9c2be84c9087610f4131823f048e0bd413f81ed05da0a1c1748261029a077c170848f02ae0b7412e816103a211dc0b582d702ea070c14e81bd036e06bc0d3819f032e063c0c382a7053e09240bb84170a8a05b407c816302020564078814f0a460a2411c828104de04e409982748afb00040058009002a000c0078007002600441d383a5075a111422384490882107c210842308c2119c2438017023600e411a82370476090412c825b04be047c134803b041a08c410481f503de0bac0f082df03a60b640e2857b02320884088825705a20b3c0db81c3035e0b5c0d381d1033e0b740cb81df05c6063c174825d03da0bbc23b82f504c2098c24784c3098e12e4123858101a6031406585230a8a08e4124826f054e09d414e813302ea04e40b5813d02c20a1c0ab814c8b03002c009845308b200bc01a8039045a08c42bd8119017a02fc06185770aba089c21684930aa9161e000800b0006003c003801300220e9c1d28441083e10842118017023600e411a82370476090408f8269041a08c42bd8119044204442c18185054a05fc1248177082a105c209816d0a8a058c07c81590202053c07882890a4608e41378275026604e409e8281050e08fc0a6840502ae091c0b0829d02ea05aa2c4c00100160024001800f000e004c0028011074e0e941d68445088e1124220841f0842108c22b846108ce121c00b8019003a046c015803909d208d411b823b0482096412d825f023e09a4106823105fa0c642bd81170232088418a81110b06060c0c581930336068c0d581b30a361624022805d00f607b402b806900fa0ba4024805100c2019403981df05ba074416b81c30b0e095c16682cf038206d416a81ad039e069416d819d056e07740ca824f05ce063419a81eb030a0a94278858106560dcc1b582130652091c12485050a020a7420a8417082611ac1e783d10afa13fc0ba85450446162c0b580f9041e0584080815701e205342918287047204f41378139026609d22c3c0010016000c007800700260e9c1d28445088e1124220841f0842108c2308467090e08d411b823b0482096412d825f023e09a40938273026204dc21d843d0b0e08fc12381eb04fe0b9c14381dd029a0b6c0ab81cf02c20b540b581c102ea06ec14e81b5030a06b40c681a5033a06522c5c00709ee0d0c284457d8002002c001800f000e004c1d383a5075a111c220845709d20c641a4857d09fe14022bfc0090006003c0038013000a00441d383a5075a111422384490882118423384870046046c274825904b6097c2bd811704420c5418781110b06060c0c5819307c20e3410c83df07ba0f6c1ec851b008a017403d805700d201f4023804900960134028805300aa018c032807309ea11ac2bf832b06e60dc41b5832909f216240f682e903be0b740e882d70386162c12782b7034a06b40da81bb059e070412b82d50b0e073c0f582db05ce07722c5c0010016000c0078007002600141d383a5075a111c2208457002e007c015803909d2083411883190af6045c187834d0a02147427f83550446142419f834709d6085427945898012005401d820903e60bd417c826309ca09922bfc0010016000c00780070026001400883a7074a0eb4222844708921104229845908c2119c243811b006600e4274825904b6097c01d823105fa08240fa81ef05d6078416f81d305b207142bd81170232088418a81110b06060c0c581930afe13c418b822b066e0cd41278519056e0de40d281ad036a06ec0e082d5039e0b6c0ee82e703d6161c12b82cf05a216140e181b705ae06bc16281d1034e094c16e82b9085a155c0ef8195017a0ba40c680d305de0a9406582610492123c20b84130a8d161e00480150076132426d826304ca0be41794585800e004c222844708921184233848704b2096c12f803b041207d40f782eb03c20b7c0e982d9038a15ec08c82cf05a2070c0db82d7058a074412982dd093e077c13082ef05d1160e000800b0006003c0038013074e0e94220841f0842108c11a82370476090408f8269024e09cc098813702760a140a5815502be05a40b9817d053605d4123816b080a058411f815704fe053414345818012005401d84c709b2098c13282f905e515fe00080090006003c0038013000a00441d383a5075a111422384490882008c27482fd0af6045c18a830f071a08642bf851b008a017402b806900920134029806309e213d427c833508d60dd428c457f8002000c0078007002600141d383a5088213a417e857b022e0c541bd836509f213c40208057009115f60048003001e001c00983ad088a111c2248391069e146c28c804500ae014a2bdc1150225) (q (ReplayFast.packedGroup 6 0x10ec21e8263047e091c17a827f03da0a1c174814d03be055c16e816103a205ac16b817503860a740de8185036e06340d78195034e0ae22c2c00b000e004c0088445088e1124229845908c2119c243803904b2096c12f803b046208240fa81ef05d6078416f81d305b207142bd81190b060b442c282cf036e070c0d782c505ae069c12981d1057210b42ab82dd032a037c0ef82e3031a03bc174825d054a03b40f6824905ea105c13184bf0aed16360008003001e001c009800500220e9c1d283ad088a111c224844108c2119c24384e904b2096c12f803b05fa0c6410481f503de0bac0f082df03a60b640e2857b022e046418a85830306062c0c9819b034606ac0d9858d079e162c12b82cd05a207040db82d5035e073c0d382db03ba0b9c0f5858f04c612e42be84bf04ba0b8417182e905ba07b40e881f305ae07dc0e181fb04060b3c27881b506d606b428281a5056e093a2bec0010006003c0038013000a0e9c1d28445088e1124220846108ce121c08d802d007213a412c825b04be08c417e83190af6045c08c8221062a04442c181830316064c2be83eb08e21644278807903f601f40fb807503e607b417682e904c2077c17084c305ba09742c081d101a60b5c06781c30ad20b3c11281b50a0a06b412781a5056d16460008003001e001c00983a7074a11142238449088211842338487003a00e4274825904b6097c01d8231063208240fa857b0232160c1b582130b2206940d681b5059e070c16b81d105ba077c17481ed05de07cc13081f7091e130c10185810a0a034c12780cb057215140ca8249031a0a922c8c0010006003c0038013074e0e94220803909d208c418c857b0232160c0c1818b0326067415b8195049e063428282a5040609240fb84150a8a07cc06582ed01a6098426185808b1f0004001800f000e004c00283a7074a1114223844908821184233848709d2096412d825f00760bf418c82090af6045c18a85830306062c0c982f505e607b40fb82e903f6080c0ef84f105ba0dac0e8850505ae093c0e182b7059e06940da81ac8b1700040058009002a000c0078007002600141d383a5088a111c2248441083e1084211846108ce121c2748235046e08ec120825904b6097c08f8269024e09cc098813700760bf418c82090af6045c18a84c9087610f42c58263047e091c0fb82f504fe07ec10181ed050e13c4174814d06d6077c0ab850505ba058412781d102d60b5c0ba81c3053a06f40c281b7031a06bc0ca81a705711636000800b00120054001800f000e004c0028011074e0e9422284470892110420f84210846118423384870032046c01c84e9046a08dc11d824104b2096c12f811f04d2049c1398131026e00ec11882090af6045c08c8221062a0c3c088858d07d60f9c1f2840b08e2083c2c784c9087610f42c58263047e091c0fb82f504fe07f40ff81ed050e13d427b82e9029a11ac19d81df02ae0b740b081d102d60b5c0ba81c3053a06f40db81af034e067c0cb818f030e0a9c14f824902ee105420b854702da032c0b180d302b202e4148853907ee090a2c7c0010016002400a8003001e001c009800500220e9c1d283ad088a111c2248441083e10842308467090e007401c84e904b2096c12f803b04620bf410481f503de0bac0f082df03a60b640e2857b022e046418a85830306062c0c9819b034606ac0d98257059a0b440e081b705aa06bc0e781a705b6067c0ee82e703d6163c2c8818d054a092420a84170a8e029406580e501f202d406980ef0202022c0468091013602e406b80f70a720fe41fa859304261044278853303f6131c0fb82f304c5164e000800b00120054007800700261124231841f0842121c00b801b004200e412f803b041a08c4104852f0a5610c41e082110a5214cc10b84c70a86098c2b784a305ea15ac0f6825d05d20b822c8c0010006003c0038013000a00441d383a5088a111c224844108c2119c243803909d2096412d825f007608c417e8319041207d40f782eb0af6045c08c8315032a0acc0ce81a5035a06d416781c305ae074416e81df05c60ba412e81ed05de07cc17a826103ee098c0fd81ff040212e426184f109ee16041b6836b068a0d0c06980cf0ad215ac23e84fb0499163e001800f000e004c0028011074e0e942248441090e13a412f857b022e0c54187846b09ea07f40fb81f305e607b413182e9097e0b8412e458d8002000c00780070026001400883a7074a0eb42228447089211042308467090e0074274825904b6097c01d82fd063208240fa81ef05d6078416f81d305b207142bd8117062a0c3c2be846b09ea01c404181fd00fa021c0fb80790102162c278825706d6084c19482d10a0a161c0db824f031a06bc0ca81a7057115f6000800b00120054001800f000e004c0028011074e0e941d68445088e1124220841f0842108c2308467090e046c01c84e9046a08dc11d824104b2096c12f811f04d2049c1398131026e08c417e857b022e046411083150222160c0c1818b0326066c0d181ab036615f427881fb03ee07cc0f682e903be0b740e882d70386162c12b82cd059e07040da82d5035a073c0d282db033a0774170819505ce09740c681eb05da11dc0c282a505e609841248263091e105c26384c3048e160414e80d302ea032c0b5854502c210440ab823f029a) (ReplayFast.packedGroup 5 0x800b00120054001800f000e004c00283a7074a111422384490882107c210842308c2119c24384e9046a08dc11d824104b2096c12f811f04d2049c1398131026e00ec17e83190af6045c18a857f09520d941c1858309b610ec21e8265047e091c17c827f03e60a1c0f6814d05d2055c0ef816105ba05ac0e8817505ae0a740e18185037a06340db8195035e06740d381a5057206b412781b50376070416a81cf05b6077417381eb03e20bdc0fd820309e20dac28245838002002c0048003001e001c009800500220e9c1d283ad088a111c224844108ae11842338487023613a412c825b04be00ec17e8319041207d40f782eb03c20b7c0e982d9038a15ec08b811904420c5408885830306062c0c9819b034606ac0d9857f06fe0df41bd83650706095c16682d1038206dc16a81af039e069c16d81dd05ce07ac0f8858903e607b417682e904c2077c170848f05ba09740e8847705ae070c16781b5035a0b0c0d2819d056e0654127818d054a092420b858709e2012403c805700fa010c03a85050a060cc427f45878002002c00480150006003c0038013074e0e94220841f0842005c00e803909d2083411882fd063215ec08c857f09520dec1b2838507060db41b58213065214142c3854500da080c05280e500de0bdc05a80ef00d6099404680d709b214cc1e0852b085a143412945898002002c00480150006003c0038013000a00441d383a50882107c2108423003a046c01c84e9046a08dc11d8241023e09a401d823105fa0c642bd81170232088418a81110b0615fc254837b06ca0e0c0fb82f903f6080c13284f109b20dac1098329048e141412782b9032a06340c282a50b0e0a7412483eb02ea105420b854502d602940b080b502ae02340a68533050e0f8c09e8239027209bc09982748aff000400480150006003c0038013000a00441d383a5075a1114223844908821184233848709d2096412d825f00760bf418c820903ea07bc17581e105be074c16c81c50af6045c08c83150b06060c0c581930336068c0d581b30afe162426b838b07120e1c1b383930b0a16341e8858b04ae0b3416881c1036e0b540d781cf034e0b6c0ee82e703d6163c13184b90afa12fc12e82e105c60ba416e81ed03a207cc16b81f7038607ec10182cf09e206d41b581ad0a0a069415b824e8b0b00040058009002a000c007800700260e9c1d283ad088a111c2248441083e1084211846108ce121c0198235046e08ec120825904b6097c08f8269024e09cc0988137007608242c181830316064c1158337066a093c15b81a5035a06d42c282570992)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x1008000000001200104200000082000000040400800061001240 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1008000000001200104200000082000000040400800061001240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x10006003c003801305f60bfc1d3844109d1)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x8000000000000000000000080000000000000000020002240 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000080000000000000000020002240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x4dc10682310af604642c181830316064c0cd81a3035606cc2c0838b07120e1c2be8247095a10f42028257047e0b34167827f038206d414382d5035a073c0d282db033a0774170819505ce09740c682ed030a0a94130817f0492123c0bb854702da03940b180ef02b203641488243093214da2bec0010016002400a8003001e001c009800500220e9c1d283ad088a111c2248441083e108421183e907ae101c2308467090e005c00e803909d208d411b823b0482096412d825f023e09a40938273026204dc106823105fa15ec08b8119062a16142c0838b07120e1c14f817702da058c0ac857d04ae132421d858904c608fc0c282a704fe06341248287032a1054148819d048606940d681b50376070416a81cf05b6077417082e704ba07ac17682f304c207dc24c81fb0a6e13c406c821301de03942a2457d8002002c001800f000e004c0028011074e0e9422284470892110420f842108460fa41eb840708c2119c2438017007208d411b823b0482096412d825f023e09a40938273026204dc09d8285041a08c42bd81190b06060c0c581930336068c0d581b30b020e2c1c48387059a0b3c0e081b505aa06b40e781a505b606740ee82e1032a0b9c12e818d05da06141528261053a0924247817502d605840ab814d051e0a1c121827f093208fc29b841101b2151407780e48b0300040048003001e001c0098005074e0e941d68445088e1124220846108ce121c274825904b6097c17e857b022e0c542c2851b008a01ec02b807d008e0124025804f00a20154039858103da0ba40ef82dd03a20b5c0e181bd036e06bc0d3857d049e0cd4278832b06da0dac19485868b03002400a803b041216140f982f505f2098c27282648b0f00040058003001e001c009800500220e9c1d283ad088e110422b8017004e00e4274820d04620c642c285010a0a13fc1e8834d0a3a161c275821d067e0d6427d45878006003c0038013000a0e9c1d28441003e13a42bd8117061e0cec1a98357042a13ca2c2c0010016002400a8003001e001c009800500220e9c1d283ad088a111c2248441083e108421183e9080e11b42308467090e046c01c800d09d208d411b823b0482096412d825f023e09a40938273026204dc09d8285046215ec08c82210222160c0c1818b0326066c0d181ab036612a41bf837d06f60d941c18585049e161c0fb81f303da0ba40ef82dd03a20b5c0e18581036a06b40d2819d032a0ac40c68185054a092420a858904ae0b340e082d5039e0b6c0ee82e105ce09740f582ed03e2098417b826509b2135426882470a8e0a7406580f902ea034c080816b016e03dc0b085210ad615a40ab847909320a3c126831d04851626000800b0006003c0038013074e0e94220841f0842108c11a82370476090408f8269024e09cc0988137087610f411f824704fe0a741438175029a05ac0b081568b0f0004001800f000e004c00283a7074a110427482fd063215ec08b831503f6080c278836b0a091616000800b00120054001800f000e004c1d383a5075a111422384490882107c210842308c2119c2438235046e08ec120825904b6097c08f8269024e09cc09881370076160c0c1818b03260adc0d281ad036a161412b84db087610f4132823f048e0be413f81f3050e07b40a682e902ae077c0b082dd02d607440ba82d7053a070c0c281bd031a06dc0ca81af034e0ae22c2c0010016002400a8003001e001c009800500220e9c1d28445088e1124220841f0842108c1f4840708da11842338487023600e400684e9046a08dc11d824104b2096c12f811f04d2049c1398131026e04ec142803b046208240fa81ef05d6078416f81d305b207142bd8119044204442c1818303160b4416781b7038606bc16b81a703a20ae416e81950562077c171818d05d209740c282a503da0bbc12481f304c2105417c826509b2135426882470a8e0a7406580f902ea034c080816b016e03dc0b085210ad615a40ab847909320a3c126831d0485160e000800b0006003c0038013074e0e94220841f0842108c11a82370476090408f8269024e09cc098813702760a140a5815502be05a40b9817d053605d4123816b080a058411f815704fe0534143458180120054001800f000e004c1d68445088e11242308467090e096412d825f03760b3c0e0825705aa136c0e7826505b60bdc0ee81f103d60b9a2bec0010016000c007800700260e9c1d283ad0882107c2108423046a08dc11d8241023e09a40938273026204dc09d8285029605540af816902e615f415c8247032a0a6c0c68183030a062c14e819302ea0adc0b581a502c206b40ab81b5029a0b3c143825704fe10ec11f457f8016001c0098005002211142238449080e11b4229845908c2119c243803904b2096c12f803b046208240fa81ef05d6078416f81d305b207142bd811905a20b3c0db81c3058a0b5c12981d105ba077c17481ed05de0bd413082630986124c2ad857701be03bc076457d8002002c00480150006003c0038013074e0e941d68445088e1124220841f0842108c2308467090e08d411b823b0482096412d825f023e09a40938273026204dc01d8209098e10f4202826304ae08fc17a827f03da0a1c174814d03be055c16e816103a205ac16b8175038605f41678183036a062c0d68193034a0ada2bdc1150225) (q (ReplayFast.packedGroup 5 0x7142bd81170232088418a81110b0616142c0838b07120e1c2be81c305ae074416e81df05c60ba412e81ed05de07cc17a826103ee098c24784c303f6080426484c709e2095c123836d06d6084c19482d1036e06bc0d3819f032e063c2c580d3018a0324065854504920a9c152829d031a05d40ca82b302d606740b082bf02ae05341478287027a09fc09c823f026609d413782390b0e0f8c293458b8016004c0028011080e11b42298459005e00d401c822d046215ec08c8585017a02fc06185770aba089c21684930aa915f6000800b00120054001800f000e004c0028011074e0e941d68445088e1124220841f0842108c1f4840708da114c22c846108ce121c00b801d023600bc01a8039001a13a411a82370476090412c825b04be047c134812704e604c409b813b050a00ec106822d04620bf410481f50af6045c08c8221062a04442c181830316064c0cd81a3035606cc2c2858107160e241c381bd036e06bc0d3819f032e063c0c3857d03e60bd40fb826303f6080426484c709e2095c123836d06d6084c19482cd059e07040da82d5035a073c0d282bd05b606740ca82b1031a0614152829d049205d420a816b0a8a058405280cb01ca03e40ab80b501a603bc080828f011a02dc05e80bf0186036407885330a420f8c293858704ba0b8417482ef04c2130c2bb855d044e10b424985548b0f0004001800f000e004c0028011074e0e9422083e907ae005c01b84e9041a0c6423c847b049a094418e833f048613ec11785368afb00040058003001e001c009800500220e9c1d283ad088a111c2248441083e108421183e9080e114c22a846108ce121c00b803909d208d411b823b0482096412d825f023e09a410682310af604642c0838b07120e1c0f682e90afa0c74183858704ae10ec21e8589047e091c0c282a7053e06341248177032a0acc20a816d033a09340b181a502b206b40a781b5051206ec14081c102720b5409981cf04ea0b6c13781dd05c208e4173825d081a11e4176854504c2039424880ef01ba152a2c3c0010016001c0098005002211142238449083e0fa4203845308aa11842338487002e00e4006825904b6097c10682310af604642c181830316064c0cd81a3035606cc2c0838b07120e1c16682cf038206d416a81ad039e069416d819d03ba0b840ca82b105ce09740c6824d05da0a941308249091e124424d854d019a037406980ef016e0394290840d0a8915f6000800b002a000c00780070026001400883a7074a0eb422284470892110420f842108460fa41eb840708c2119c2438017007208d411b823b0482096412d825f023e09a409382730262) (ReplayFast.packedGroup 3 0x9002a000c007800700260eb422284470892118423384870066096412d825f007608242c181830316064c2c28581071615ec1158337066a093c15b81a5035a06d42bf825709921624131818505ea06340f6819505d20ae40ef81a705ba06bc0e881b705ae070c0de457b8002002c00480150006003c0038013000a00441d383a5075a111422384490882107c210842307d2101c2308467090e005c00e811b007213a411a82370476090412c825b04be047c134812704e604c409b813b050a00ec106823105fa08240fa81ef05d6078416f81d305b2)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x1008000000001200204200000082000000040400800061001240 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1008000000001200204200000082000000040400800061001240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x283d30021)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x200000000000000000000000000000002000 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000000000000000000002000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x841d0015)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x8000000000000000000000000000000080000000000000000 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0xee42018235047e091c08f803b041215ec1ca8397046e08ec134812704e604c409b827f0286052c0aa815f02d205cc14d81830b0a074416e81df05c60ba42c081ed03e60bd40fb82f9040e16222c1c0010016002400a8003001e001c0098445087215ec1ca839705f60c6425484a507060e042c1825709de074c2c3803d00ee118402b807d04b2014403982d90afe071428182d1049e06dc15c81af034d15ee000800b0012000c0078007002600442228447089211041e183bb080610e400b811b0072003411a823f048e00ec1068231041207d40f7857d023208841f98409022208cc08e82670246049c2bd839905fe0c7c1d4823b04ae09cc098813704fe050c0a5815502be05a40b9829b030616140e8858b04820a1c0a6815702c205ac0ba829d030a161c0c6846108ce121c0ca825904b6097c16e82eb03be0b8c0f082e905be07b417781d303e60bd416c81f705f20714101820705a216240db837f06fa0dec1c18381035e098412e81a7091e11dc0cf82b9032e0acc127818f0a0e0a9c1978249049a103c24885450a5e039407780d68b1700040058009002a000c00780070026004422284470892110c1e18403023600e411f8247007608c410481f503de15f408c822108120444226844f08be1194242842304b2096c12f824b05ba0bac15581df05c607840ca82e905be06740f682ef03a607cc17a82d903ee0be40e28203040e0b440db81af034e0afc0cf82b9032e093c1568185054a0a740ba816b02c2055c0a68145050204e4099827504de1624254837f06fa0dec1c1838104ca098412e82490a0e1354268848f08ee0cc4196854704a208e40528427016a023c29d4589801200542be811904c61394132838b07120e1c1c9838f04c2097424784c30b111616000800b000e004c22284430b0a117c211825904960b5c15581c3032a0b3c0ce81b5035a06922c2c003001e001c00984450882100c1238241050e05340ab816102d605d414e81850b0e0634230819504b2067416b81a5038606b416781b48b13000c00780070026004422284410806005c00d811b006200e4123820d046215f408c822107e610240888477097e16241208287029a055c0b0816b02ea0a740c28587031a11840ca8259033a0b640d281c5035a0b4416481b7035e069c0cf81970566063c1538249081e151407280ef01ae14bc295822909221254108824d04aa0d0428945898016003c0098011007208c42be811907e61024225844f08a214f406d80ef01c603b429c843f0aed15ee000800b00120054001800f000e004c0088445088e112422183c30772100c21c811b007208fc123803b046208240fa81ef0afa046411083f30812044411b857b04d60c0c1828325075604a412b812d026204dc13f8143029605540af816902e60a6c0c185890896114422f8465090a108c12c825b04be092c17582ab03c2065416f819d03a6069416c81ad038a06d416882cf036e070c0d782c505ae069c0e8819f05ba065c0ef82e3055a0ba415281ed05de07cc17a81f705f208142c2826309ca09941c58389070e098412e8249091e130c23b840f0a7a151405d80d30195162600480150006003c00380130022111422384490882100c00b811b006200e4123803b041a08c410481f503de15f408c822107e610240888241050e05340ab816102d605d414e8185031a06540ce81a5035a06d416781c30b0e1184233848704b2096c12f82d705d607440f082dd05be077c17181d305d20b640f682ef038a07cc17a82d103ee0be40db82c9040a081c0d782c5034e067c0cb818f054e161413184e504ca0e2c1c4838707260e3c130825d0492123c23b840f0a8a039407780d70a5e08a424a851504a916160048011002e046c0188039041a08c42be811904420fcc204811106fe0df41bd83850702098412e8249091e11dc207854501ca03bc06b852f0452124c28782528b0f002c00480150006003c003801300221114224844307760ee408d8039001a00ec118820903ea07bc2be811904421024088824b0a3e0ab40448103032e02d4087819f0142029405780b30216069c0d781b705a207140e581d10b0e077c0f285850b0616040e981cd05b2071c12c82d3091206e412f81b105d60ba40d482e303da06840f982f503320be41578265054e1394131837f06fa0dec130825d0492123c23b84d10a8d16160048015000e004c2228447007608241c583890952161426684890916098c12c825b05ea0b640f681d303ce078416f4585800e004c0088449023600ec10481f503de15f4110811104be0bac17482e30b0a11dc12e4587800e004c222844703b20b740e9825b05b211a412c4585801200540078007002600442238463023600e401d8231041207d42be81190442102408881ed05de0bd413082630996130c12d855f05ba116c25e82e30aee097421f849d0ad611cc29c4583801200540038013088e112401d820903ea07bc0ec81df0b06097c17482eb03da07840f982df05f2096c26f82648b07002400a80070026111c01d84e10916099412d82f905be07cc0f081ed03cd16060048015000e004c224803b041207d417682ef03e60ba417c825f09c209922bfc0070026111c2218029043e13fc27e83230a0915f608a81128af7000c00780070026110c22083bb0772003427384e90af1) (ReplayFast.packedGroup 5 0x6dc0d781a7057e067c15c8197049e0ab40c2829d02ea05ac0b08157029a05141408139026609d4137857d040607dc17b82f304ca1394131457d8002002c00980050022046c0168039046215f408c8221081204442bd82fb0632160c225844f0a061404235834d044a0cc4196825d04a208e423b848307aa15a429c80cf01a602e22c1c0010016002400a8003001e001c0098011088a111c224844308820f0c1dd83b9080610e401c800d046a08fc123811f046215f408c84090af60e541cb82fb05fa0c6411b823b04d2049c1398131026e09fc1208287029a055c0b0816b02ea0a740c2818d032a06740d281ad036a06ec0e085830b1e092c28f8587055a022406a810304ae065c05a80ef021e0d7c253835d06b6067c05780b301d6042c2c681a703da06bc0db81bd038607240e7859303a2072c16b81c504b206fc23484890372096c12f81b1058e0b6c17481a903ba0b8415d82e7049e07ac0f8859104ca15d417b84c1097a080c10285770a0212ec1b7850b04a516460008009002a0014008811b005a00e4118857d044204442bd82fb0632139413182f303ee080c281850108d60d34112825d08ee13542b44593800e004c223844903ae07742c981eb0b2211a4244825b04be0b7417481de8b23002400a80070026118c01d859104c60bcc17c826509c2137c2af4593800e004c223844903ca0b9c0ef825f05ba122c12d459180120054003801308c61334265855e8b1f00040058009002a000c007800700261114223844907860eec1dc8403087208d411f8247023e00ec10481f503de15ec1ca8397046e08ec134812704e604c409b827f0286052c0aa815f02d205cc14d818308aa115c2308467090e096412d825f05aa0bac0e781e105b60b7c0ee81d305ce07ac0f8858f094e095c277858500b2074403482dd00ce077c17182e903da0bbc0f982f505f216222c7c00100160024001800f000a00441e183bb0772100c21c811b005a00e411a823f048e047c118857d044204442bd8395072e0bec18c8237047609a42c0825706be0d6c2c681ed05d2077c17082dd03a20b5c0e181bd036e06bc0d382bf033e0ae40cb824f031e061c14f817702da058c0ac814f05120a0409c813304ea09bc2c7826505ee080c281850108d60d341128331065a0974128823908ee120c21385690aa202bc05a80948b1f00040048015000a004408d802d007208c42be8221022215ec17d831909ca098c17981f70406140c280846b069a0894198832d04ba094411c847709aa109c2b48551015e02d404a458d8012005401d820903e60bd417c826309ca09922c0c0010016000c00783c30776)) (q (ReplayFast.packedGroup 3 0x49c1398131026e09fc0a1814b02aa057c0b481730536060c2c18465090a096c12f82eb03c20b7c0e98581094e095c277858500b2074403482dd00ce077c17182e903da0bbc0f982f505f216222c0c0010016002400a8003001e001c0098445088e112422183c307760ee42018439046a08fc123811f007608240fa81ef0af60e541cb8237047609a40938273026204dc13f8143029605540af816902e60a6c0c1858308be1194242842304b2096c12f824b05d60aac0f0819505be06740e981a5035a06d40dd81c105aa073c16d81dd05ce07ac0f885810b1a095c0f6835f06b60ba40ef82e105ba074416b81c3037a) (q (ReplayFast.packedGroup 2 0xc6411b823b04d2049c1398131026e09fc0a1814b02aa057c0b481730536060c2c18581094a0e0c1c0825709de161401e807703a2015c03e858b00a201cc2bf45818002002c00480150006003c0038013088e11241e183bb0772100c21c8235047e091c08f803b041207d40f7857b072a0e5c11b823b04d2) (ReplayFast.packedGroup 1 0x800b00120054001800f07860eec1dc8403087208d411f8247023e15ec1ca839705f6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x1000000000002200004200000082000000000400800051000240 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000002200004200000082000000000400800051000240 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x183b7001d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x2000000000000000000000000000000020000000 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j5.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b48 : plus l z d 48 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j7.mpr trivial)
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j8.mpr trivial)
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b64 : plus l z d 64 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  by_cases h_78 : (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1)
  ·
    have b78 : plus l z d 78 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 13 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_78)
    by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
    ·
      have b14 : plus l z d 14 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 13 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_14)
      exact peel_all [29,157] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b14,b78]) rfl
    ·
      have b14 : plus l z d 14 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 13 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
      exact peel_all [6,9,24,28,30,47,58,97,103,129,134,153,157,204] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b14,b15,b23,b29,b48,b51,b64,b67,b76,b78,b102]) rfl
  ·
    have b78 : plus l z d 78 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 13 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_78) (eq.mp a))
    by_cases h_14 : (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1)
    ·
      have b14 : plus l z d 14 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 13 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_14)
      by_cases h_97 : (∃ i,(z i).2.val=32 ∧ (z i).1≠(z 0).1)
      ·
        have b97 : plus l z d 97 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 97 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 32 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_97)
        by_cases h_33 : (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1)
        ·
          have b33 : plus l z d 33 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 32 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_33)
          exact peel_all [67,195] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b33,b97]) rfl
        ·
          have b33 : plus l z d 33 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 32 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_33) (eq.mp a))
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
              exact peel_all [13,141] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b6,b70]) rfl
            ·
              have b6 : plus l z d 6 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
              exact peel_all [6,9,12,24,29,30,47,58,66,97,103,129,134,141,153,156,195,204] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b6,b12,b14,b15,b23,b29,b33,b48,b51,b64,b67,b70,b76,b78,b97,b102]) rfl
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
              exact peel_all [6,9,13,29,103,195] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b6,b14,b51,b97]) rfl
            ·
              have b6 : plus l z d 6 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 5 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_6) (eq.mp a))
              exact peel_all [6,9,12,24,29,30,47,58,66,97,103,129,134,140,153,156,195,204] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b6,b12,b14,b15,b23,b29,b33,b48,b51,b64,b67,b70,b76,b78,b97,b102]) rfl
      ·
        have b97 : plus l z d 97 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 97 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 32 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_97) (eq.mp a))
        by_cases h_33 : (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1)
        ·
          have b33 : plus l z d 33 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 32 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_33)
          exact peel_all [67,103] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b33,b51]) rfl
        ·
          have b33 : plus l z d 33 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 32 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_33) (eq.mp a))
          by_cases h_81 : (∃ i,(z i).2.val=16 ∧ (z i).1≠(z 0).1)
          ·
            have b81 : plus l z d 81 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 81 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 16 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_81)
            by_cases h_17 : (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1)
            ·
              have b17 : plus l z d 17 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 16 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_17)
              exact peel_all [35,163] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b17,b81]) rfl
            ·
              have b17 : plus l z d 17 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 16 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_17) (eq.mp a))
              exact peel_all [6,9,24,29,30,47,58,66,97,103,129,134,153,156,163,194,204] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b14,b15,b23,b29,b33,b48,b51,b64,b67,b76,b78,b81,b97,b102]) rfl
          ·
            have b81 : plus l z d 81 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 81 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 16 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_81) (eq.mp a))
            by_cases h_17 : (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1)
            ·
              have b17 : plus l z d 17 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 16 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_17)
              exact peel_all [35,103] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b17,b51]) rfl
            ·
              have b17 : plus l z d 17 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 16 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_17) (eq.mp a))
              exact peel_all [6,9,24,29,30,34,47,58,66,97,103,129,134,153,156,162,194,204] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b12,b14,b15,b17,b23,b29,b33,b48,b51,b64,b67,b76,b78,b81,b97,b102]) rfl
    ·
      have b14 : plus l z d 14 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 13 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_14) (eq.mp a))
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
          exact peel_all [11,139] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b5,b69]) rfl
        ·
          have b5 : plus l z d 5 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 5 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 4 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_5) (eq.mp a))
          exact peel_all [6,9,10,28,30,58,97,103,129,134,139,153,156,204] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b5,b14,b15,b29,b48,b51,b64,b67,b69,b76,b78,b102]) rfl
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
          exact peel_all [6,9,11,24,28,30,47,58,97,103,129,134,138,153,156,204] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b5,b12,b14,b15,b23,b29,b48,b51,b64,b67,b69,b76,b78,b102]) rfl
        ·
          have b5 : plus l z d 5 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 5 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 4 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_5) (eq.mp a))
          exact peel_all [6,9,10,24,28,30,47,58,97,103,129,134,138,153,156,204] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b3,b4,b5,b12,b14,b15,b23,b29,b48,b51,b64,b67,b69,b76,b78,b102]) rfl
