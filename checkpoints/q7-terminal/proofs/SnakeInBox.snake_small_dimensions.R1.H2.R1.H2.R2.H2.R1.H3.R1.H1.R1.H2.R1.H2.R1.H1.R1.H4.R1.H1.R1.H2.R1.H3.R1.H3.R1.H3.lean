import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4211067) (leaf 46734412128261))) (.fork (leaf 4440547) (.fork (leaf 4489617) (leaf 39729766433)))) (.fork (.fork (leaf 4243765) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (.fork (leaf 70926889590849) (leaf 16084282273381965851)) (.fork (leaf 56007327) (leaf 871577492225609516479488327712))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 442166977231) (leaf 57842559))) (.fork (.fork (leaf 72022508068867) (leaf 130303738880045)) (.fork (leaf 141304224768221) (leaf 62129454243881)))) (.fork (.fork (leaf 52615184480) (.fork (leaf 42548682827) (leaf 713101823203087120943374598160))) (.fork (.fork (leaf 130306960629837) (leaf 68727329300533)) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))))) :=
  ⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(incC true 7 14 5 (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [9, 33, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107211444477955) (.fork (leaf 139104396091565) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 72018749857795) (leaf 138005018271867)))) (.fork (.fork (leaf 130303738617901) (.fork (leaf 125908377247941) (leaf 65427854876711))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 41206341687) (leaf 4292977))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141303419363561) (.fork (leaf 57236277) (leaf 59930162339885))) (.fork (.fork (leaf 56318661) (leaf 103915996946589)) (.fork (leaf 4391265) (leaf 689)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 70926621122665) (leaf 475457037097))) (.fork (.fork (leaf 4588029) (leaf 54225993848)) (.fork (leaf 55794309) (leaf 43433863667727))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43219853397) (.fork (leaf 440421933773) (leaf 4489677))) (.fork (leaf 66528440279127) (.fork (leaf 138005018599635) (leaf 472101184289)))) (.fork (.fork (leaf 38118957065) (.fork (leaf 34636831121435) (leaf 4538825))) (.fork (.fork (leaf 120409073868827) (leaf 56728311)) (.fork (leaf 46732801187861) (leaf 4399639))))) :=
  ⟨⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 95119231787051))) (.fork (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)) (.fork (leaf 58384713) (leaf 139105066770555)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 130307766132963) (leaf 452503003883))) (.fork (.fork (leaf 69825498701911) (leaf 601)) (.fork (leaf 123709890928797) (leaf 911196409186092210184163819568))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 467537224469) (.fork (leaf 70926621089857) (leaf 67627146567755))) (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 96211495673899) (leaf 113812943986823)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 455724622579) (leaf 25840603766799))) (.fork (.fork (leaf 42817151055) (leaf 1138971334737397541162416439372)) (.fork (leaf 4506097) (leaf 470893077275))))) :=
  ⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel)),⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 107213323526147) (leaf 4243787))) (.fork (.fork (leaf 28039358603267) (leaf 4227393)) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 4260137) (.fork (leaf 132505178579145) (leaf 58384681))) (.fork (.fork (leaf 97318390046765) (leaf 4374829)) (.fork (leaf 1158785629363652716748094996564) (leaf 119311307448517))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(endC h 19 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51809779796) (.fork (leaf 56630687899719) (leaf 4588005))) (.fork (leaf 55450203) (.fork (leaf 42334217805837) (leaf 42145980485)))) (.fork (.fork (leaf 57285435) (.fork (leaf 4407727) (leaf 4325659))) (.fork (.fork (leaf 56367819) (leaf 124801751244899)) (.fork (leaf 54352341) (leaf 476933612333))))) :=
  ⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 25 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 6 (by decide)),(incC true 30 61 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578889951) (.fork (leaf 96214717030447) (leaf 70927023808577))) (.fork (.fork (leaf 43756789853) (leaf 94018647187587)) (.fork (leaf 53926305) (leaf 139104664330421)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 4440523) (leaf 48453926946))) (.fork (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)) (.fork (leaf 4374827) (leaf 137996964618299))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384741) (.fork (leaf 841863304062557166928214507540) (leaf 139105067229307))) (.fork (.fork (leaf 95111044505613) (leaf 1153833264669805403740172337234)) (.fork (leaf 49796268086) (leaf 55531042021381)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4538769) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 112706183635021))))) :=
  ⟨⟨⟨(endC h 49 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 57056031) (leaf 70926889525313))) (.fork (.fork (leaf 85216110829595) (leaf 15940131898786537499)) (.fork (leaf 44964896879) (leaf 66527500754985)))) (.fork (.fork (leaf 55614063) (.fork (leaf 42682916941) (leaf 53565813))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 57465681)) (.fork (leaf 132503030849709) (leaf 67626206978075))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 16 6 (by decide)),⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 16480603444543774819) (leaf 817101480593356629586108497930))) (.fork (.fork (leaf 130307497500845) (leaf 120407060602907)) (.fork (leaf 56548065) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 4489697) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 4276601) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4292909))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51407077454) (.fork (leaf 4473317) (leaf 623))) (.fork (.fork (leaf 53330676293661) (leaf 851768033450251791294590943256)) (.fork (leaf 62125695672361) (leaf 123709622509781)))) (.fork (.fork (leaf 4210971) (.fork (leaf 16516610251866202171) (leaf 42686259806))) (.fork (.fork (leaf 70927023349823) (leaf 113811198697607)) (.fork (leaf 58203051) (leaf 4391295))))) :=
  ⟨⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 457201197817) (.fork (leaf 55528894341157) (leaf 4587981))) (.fork (.fork (leaf 136905641205941) (leaf 57662313)) (.fork (leaf 575) (leaf 140203907735727)))) (.fork (.fork (leaf 464852542219) (.fork (leaf 48051224604) (leaf 54430859288579))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4292907)) (.fork (leaf 137997233119323) (leaf 58384725))))) :=
  ⟨⟨⟨(incC true 17 35 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 4522451) (leaf 70926889607261))) (.fork (.fork (leaf 117111747322053) (leaf 61029808365639)) (.fork (leaf 50601672770) (leaf 53332689936415)))) (.fork (.fork (leaf 4972718) (.fork (leaf 139103322218653) (leaf 53330676293663))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4571549)) (.fork (leaf 57105189) (leaf 141304358969569))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35737416622125) (.fork (leaf 85218258542619) (leaf 68727060930605))) (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 45636067449)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 443643552467) (leaf 58022805))) (.fork (.fork (leaf 4235779) (leaf 4211071)) (.fork (leaf 66527500738601) (leaf 53823291506))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 641) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 57613155) (leaf 22541129293829)) (.fork (leaf 132503030833297) (leaf 4432411)))) (.fork (.fork (leaf 4456905) (.fork (leaf 16228415060087103611) (leaf 120406926319643))) (.fork (.fork (leaf 464449839883) (leaf 4325697)) (.fork (leaf 129207986053219) (leaf 448207512287))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709085556881) (.fork (leaf 137997098901619) (leaf 58384693))) (.fork (.fork (leaf 52212482138) (leaf 631)) (.fork (leaf 437334549187) (leaf 68727597867061)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4227417) (leaf 76425118900227))) (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 138004481728715) (leaf 124801482776611))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(endC h 25 true (by decide))⟩⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 931005867408065628105368862776) (leaf 58399683))) (.fork (.fork (leaf 11545476112387) (leaf 140204578824383)) (.fork (leaf 747768376060085868192602570766) (leaf 70927023611969)))) (.fork (.fork (leaf 136901614297269) (.fork (leaf 67623924883483) (leaf 112711552868493))) (.fork (.fork (leaf 53959077) (leaf 56628540153895)) (.fork (leaf 4211023) (leaf 473577759523))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538827) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557))) (.fork (leaf 55073325) (.fork (leaf 935920755438411884356153589818) (leaf 4497955)))) (.fork (.fork (leaf 58384761) (.fork (leaf 140204713140347) (leaf 4243835))) (.fork (.fork (leaf 55530505150469) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩,⟨(monoC true 13 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 59 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4276533) (.fork (leaf 138003407855771) (leaf 4432411))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 70926889525345)) (.fork (leaf 16079778123998781467) (leaf 136905372803273)))) (.fork (.fork (leaf 871577492225609516479488393248) (.fork (leaf 665) (leaf 35738356211759))) (.fork (.fork (leaf 141302345244833) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 52883652708))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 68727329169461))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)) (.fork (leaf 4243763) (leaf 123709622493385)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 16516663028425121947) (leaf 132507057627309))) (.fork (.fork (leaf 56531679) (leaf 4309265)) (.fork (leaf 792339658304644129070137081888) (leaf 54532587))))) :=
  ⟨⟨⟨(incC true 16 32 5 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72019286728707) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 55401045) (leaf 615)) (.fork (leaf 139103053652125) (leaf 35736342732817)))) (.fork (.fork (leaf 4309361) (.fork (leaf 1064700371365736244199323451438) (leaf 35737416605737))) (.fork (.fork (leaf 68726792233005) (leaf 16516627844052246619)) (.fork (leaf 139100905971885) (leaf 124801482793059))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 5014110) (.fork (leaf 54303183) (leaf 4407759))) (.fork (leaf 53331750395977) (.fork (leaf 58186665) (leaf 4301323)))) (.fork (.fork (leaf 54494462076) (.fork (leaf 457066963705) (leaf 645))) (.fork (.fork (leaf 53778831) (leaf 29140078370853)) (.fork (leaf 4506061) (leaf 123705863938193))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),⟨(monoC true 30 9 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57645927) (.fork (leaf 40134925950981) (leaf 68725718556749))) (.fork (.fork (leaf 569) (leaf 4587977)) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 464718308107) (.fork (leaf 46732801122309) (leaf 54876693))) (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928))))) :=
  ⟨⟨⟨(monoC true 27 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 22 44 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 70926889607285) (leaf 124808194449539))) (.fork (.fork (leaf 55253571) (leaf 40669405231)) (.fork (leaf 139103322218701) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 57088803) (leaf 66526426865737))) (.fork (.fork (leaf 85216110796811) (leaf 67627146567723)) (.fork (leaf 56171187) (leaf 138001394393243))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 45501833335) (.fork (leaf 69823350956063) (leaf 443509318355))) (.fork (.fork (leaf 4538785) (leaf 58006419)) (.fork (leaf 4555181) (leaf 4440573)))) (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 639) (leaf 439079592649))) (.fork (.fork (leaf 4342049) (leaf 1138976170883411369896697167948)) (.fork (leaf 4530727) (leaf 53332555767885))))) :=
  ⟨⟨⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(incC true 5 11 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 136904835801289) (leaf 16480616639220310139))) (.fork (.fork (leaf 45631544647683) (leaf 46843117578)) (.fork (leaf 4260161) (leaf 4588001)))) (.fork (.fork (leaf 448073278175) (.fork (leaf 4276521) (leaf 114912724066449))) (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 11 22 5 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51944013910) (.fork (leaf 131407277777123) (leaf 629))) (.fork (.fork (leaf 53330676293649) (leaf 67627683438675)) (.fork (leaf 822024830477183337389646970892) (leaf 123709622509769)))) (.fork (.fork (leaf 4358529) (.fork (leaf 4342043) (leaf 16228362279233740827))) (.fork (.fork (leaf 138004616012003) (leaf 461765157637)) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960))))) :=
  ⟨⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912858317001) (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777))) (.fork (.fork (leaf 58383297) (leaf 70927023743073)) (.fork (leaf 85214231765019) (leaf 136905372803301)))) (.fork (.fork (leaf 55958169) (.fork (leaf 653) (leaf 67624193450011))) (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 56628003282983) (leaf 134705544077493))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 18 5 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99513654485013) (.fork (leaf 4596271) (leaf 4571547))) (.fork (.fork (leaf 56892171) (leaf 42336097181701)) (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 55056939) (.fork (leaf 137996964552795) (leaf 4456953))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044)) (.fork (leaf 139105067163771) (leaf 95115071070253))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 13 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 4555235) (leaf 4571537))) (.fork (leaf 452368769771) (.fork (leaf 599) (leaf 123709890928845)))) (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 4456943) (leaf 53332287332425))) (.fork (.fork (leaf 4210991) (leaf 70926889394241)) (.fork (leaf 85218258313243) (leaf 67627280851043))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 14 28 4 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15935627749403353115) (.fork (leaf 56138415) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 671) (leaf 53331750412365)) (.fork (leaf 140204444672231) (leaf 473980461859)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4473301) (leaf 455590388467))) (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 4260129) (leaf 1138976170883411369896696709196))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 470758843163) (leaf 67626341195803))) (.fork (.fork (leaf 1267728283084220674327277207680) (leaf 136903762026697)) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503)))) (.fork (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 463241732871))) (.fork (.fork (leaf 125909315919971) (leaf 792339655980340863884071403552)) (.fork (leaf 4522465) (leaf 54680061))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 58384669) (leaf 4407803))) (.fork (.fork (leaf 4268551) (leaf 56630151028807)) (.fork (leaf 4506085) (leaf 55433817)))) (.fork (.fork (leaf 24740957888517) (.fork (leaf 41877512257) (leaf 1178595087991454503742496538716))) (.fork (.fork (leaf 110510650499207) (leaf 435857973953)) (.fork (leaf 4391281) (leaf 57269049))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),⟨(endC h 13 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel)),⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35737416605713) (.fork (leaf 119311441764553) (leaf 4243739))) (.fork (leaf 16512106102483017787) (.fork (leaf 812149115899509319876720771140) (leaf 56351433)))) (.fork (.fork (leaf 5218911) (.fork (leaf 54335955) (leaf 62128917192781))) (.fork (.fork (leaf 476799378221) (leaf 70927023808625)) (.fork (leaf 136904835915977) (leaf 55827081))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43488321625) (.fork (leaf 440690401997) (leaf 472369652513))) (.fork (.fork (leaf 38655893521) (leaf 114912858317003)) (.fork (leaf 132507191861423) (leaf 48185458718)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 55024167) (leaf 137997233119291))) (.fork (.fork (leaf 4571563) (leaf 140204578398331)) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))))) :=
  ⟨⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),⟨(incC true 6 13 5 (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 61029808365607) (.fork (leaf 452771472107) (leaf 69825498701855))) (.fork (.fork (leaf 139103053717709) (leaf 4473223)) (.fork (leaf 53002939) (leaf 4227441)))) (.fork (.fork (leaf 467805692693) (.fork (leaf 1064700371882245078263190896686) (leaf 26941189365777))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 460288582399))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel)),⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 1 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 9 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001260044443) (.fork (leaf 4342113) (leaf 681))) (.fork (.fork (leaf 62128917192783) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 4235779)))) (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 53746059))) (.fork (.fork (leaf 54428711542787) (leaf 4424141)) (.fork (leaf 69827109511255) (leaf 68725987057741))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 17 5 (by decide)),⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555265) (.fork (leaf 18144022454295) (leaf 4473289))) (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (leaf 4358465) (.fork (leaf 133606032564323) (leaf 132505178579089))) (.fork (.fork (leaf 137997098901611) (leaf 72022508003331)) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440517) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (.fork (leaf 66528306044981) (leaf 4243789)) (.fork (leaf 1228113899115955196763739390064) (leaf 757673105447744466510940487698)))) (.fork (.fork (leaf 80823165411331) (.fork (leaf 18143888236557) (leaf 62129856897103))) (.fork (.fork (leaf 16512158879041675419) (leaf 138004481728683)) (.fork (leaf 56498907) (leaf 124802288148579))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133) (.fork (leaf 70922862583841) (leaf 54483429))) (.fork (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032)) (.fork (leaf 478410187567) (leaf 37933755179011)))) (.fork (.fork (leaf 131403384971311) (.fork (leaf 747768376060085868192602603534) (leaf 70926889590897))) (.fork (.fork (leaf 85216110813211) (leaf 16084264681195659291)) (.fork (leaf 136904835899593) (leaf 55990941))))) :=
  ⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 44025258081) (leaf 112711552966797))) (.fork (.fork (leaf 442032743119) (leaf 57826173)) (.fork (leaf 134702322573365) (leaf 134702322065461)))) (.fork (.fork (leaf 466194883345) (.fork (leaf 55530236715013) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4424081) (leaf 451160662759)) (.fork (leaf 95110776053773) (leaf 139105066262651))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 7 14 4 (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 23 47 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 58384765) (leaf 70925010083873))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1228113899115955198964373520496)) (.fork (leaf 470624609051) (leaf 97318524526737)))) (.fork (.fork (leaf 4276531) (.fork (leaf 136904298930389) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 16512158879041937563)) (.fork (leaf 817101480593356630685620125706) (leaf 102814874558491))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(endC h 61 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 734096635537178628) (.fork (leaf 4456929) (leaf 72020360470531))) (.fork (.fork (leaf 138004481400955) (leaf 4243757)) (.fork (leaf 1119166712108022117865006071876) (leaf 4440549)))) (.fork (.fork (leaf 55417431) (.fork (leaf 41743278143) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 53188935) (leaf 4334095)) (.fork (leaf 57252663) (leaf 141304224751857))))) :=
  ⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 16 [1, 2, 4, 8] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 5 (by decide)),⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 950815326183454880137596502112) (.fork (leaf 120406925860891) (leaf 16512123694669062235))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (.fork (leaf 141304358985967) (leaf 54628696190)) (.fork (leaf 55810695) (leaf 440556167885))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 4538829) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 139104933028021) (leaf 472235418401)) (.fork (leaf 51132995575837) (leaf 38521659407)))) (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 140203907735759) (leaf 47782756376))) (.fork (.fork (leaf 54893079) (leaf 132506252353681)) (.fork (leaf 137997233119339) (leaf 4211027))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel)),(carry (missingC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384719) (.fork (leaf 4243797) (leaf 140204578791547))) (.fork (leaf 4473299) (.fork (leaf 124808731320451) (leaf 128108474425541)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (.fork (leaf 69825498701903) (leaf 4972590)) (.fork (leaf 123709890863261) (leaf 53328528793617))))) :=
  ⟨⟨⟨(endC h 38 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 4538781) (leaf 467671458581))) (.fork (.fork (leaf 141304358969585) (leaf 26941189365801)) (.fork (leaf 70926084087873) (leaf 62129722662957)))) (.fork (.fork (leaf 460154348287) (.fork (leaf 679) (leaf 96216999387271))) (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (.fork (leaf 62127843434569) (leaf 4571565))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 19 38 7 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927))) (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 43433863553039) (leaf 42951385169)))) (.fork (.fork (leaf 4374817) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))) (.fork (.fork (leaf 68725987057749) (leaf 16476112489837125755)) (.fork (leaf 56695539) (leaf 4292929))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127008962797667) (.fork (leaf 54712833) (leaf 4309289))) (.fork (.fork (leaf 132506252353741) (leaf 137997233135739)) (.fork (leaf 58384687) (leaf 4391293)))) (.fork (.fork (leaf 42280214599) (.fork (leaf 4260151) (leaf 4440541))) (.fork (.fork (leaf 67627683438643) (leaf 53332555735117)) (.fork (leaf 141303956250849) (leaf 4391297))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),⟨(monoC true 11 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 22 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16223858129850556443) (.fork (leaf 138004750229731) (leaf 124801482776643))) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 931005867666333557035696324664) (leaf 478275953455)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 119311441666247) (leaf 132506789388489))) (.fork (.fork (leaf 55974555) (leaf 67623924949019)) (.fork (leaf 95118293082253) (leaf 441898509007))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 57809787) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 78624276406403) (leaf 4506059)) (.fork (leaf 466060649233) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 133605898084451) (.fork (leaf 451026428647) (leaf 137996964552763))) (.fork (.fork (leaf 4473337) (leaf 58384753)) (.fork (leaf 4407723) (leaf 841863304062557166928214507588))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)) (by decide +kernel)),⟨(monoC true 28 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),⟨(incC true 13 26 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 4358523) (leaf 124807791796355))) (.fork (.fork (leaf 65427989127267) (leaf 50064736314)) (.fork (leaf 55237185) (leaf 40266702889)))) (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 4440477) (leaf 57072417))) (.fork (.fork (leaf 66526963769429) (leaf 85216110796819)) (.fork (leaf 56154801) (leaf 45099130993))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 443375084243) (leaf 57990033))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 61027123585067)) (.fork (leaf 4522453) (leaf 66528037642341)))) (.fork (.fork (leaf 53286355050) (.fork (leaf 118209782145159) (leaf 55630449))) (.fork (.fork (leaf 438945358537) (leaf 4489713)) (.fork (leaf 67626072694811) (leaf 4243741))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),⟨(incC true 8 16 3 (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨⟨(incC true 5 11 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 61029808201775) (.fork (leaf 4211019) (leaf 127008827564131))) (.fork (leaf 4538849) (.fork (leaf 447939044063) (leaf 4227369)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 4555237) (leaf 42334217674757))) (.fork (.fork (leaf 625) (leaf 67627817787491)) (.fork (leaf 141304224686305) (leaf 62126769446957))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),⟨(incC true 11 22 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136903762043093) (.fork (leaf 4292891) (leaf 461630923525))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 53331750395921)) (.fork (leaf 58219437) (leaf 140204578889967)))) (.fork (.fork (leaf 70927023808609) (.fork (leaf 457335431929) (leaf 4571575))) (.fork (.fork (leaf 649) (leaf 30239724216359)) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel)),⟨(incC true 17 35 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 577) (.fork (leaf 4563499) (leaf 112706183602251))) (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 46734412161093) (leaf 133606435217507)))) (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 58384737)) (.fork (leaf 97318390292525) (leaf 138005018534011))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318389293101) (.fork (leaf 125908377215173) (leaf 117110136348821))) (.fork (.fork (leaf 121510330736797) (leaf 4260209)) (.fork (leaf 1064700371882249584611597336622) (leaf 141304358904033)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 86322064891931) (leaf 68726792429613))) (.fork (.fork (leaf 4366867) (leaf 46173003905)) (.fork (leaf 443777786579) (leaf 58039191))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 6 (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4555261) (leaf 66528037642313))) (.fork (.fork (leaf 643) (leaf 53762445)) (.fork (leaf 54429248413699) (leaf 4440525)))) (.fork (.fork (leaf 57629541) (.fork (leaf 53332555702301) (leaf 4465183))) (.fork (.fork (leaf 120406926254107) (leaf 464584073995)) (.fork (leaf 29139004465157) (leaf 47380054034))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4374849) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 132506252353737)) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 58384705) (.fork (leaf 34637770743847) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 62129454243913) (leaf 633)) (.fork (leaf 437468783299) (leaf 66528305913909))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(endC h 31 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 57432909) (leaf 99517815234611))) (.fork (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792)) (.fork (leaf 62129856897071) (leaf 132507057823917)))) (.fork (.fork (leaf 56515293) (.fork (leaf 1105924) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 54499815) (leaf 931005867666333557036501762104)) (.fork (leaf 7129) (leaf 70926889590881))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(monoC true 26 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 21 6 (by decide)),⟨(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85218258296859) (.fork (leaf 16079760531812474907) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 657) (leaf 53975463)) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 56924943) (leaf 49259331630))) (.fork (.fork (leaf 4407779) (leaf 4456849)) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩,⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),⟨(monoC true 23 9 (by decide)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4211067) (leaf 46734412128261))) (.fork (leaf 4440547) (.fork (leaf 4489617) (leaf 39729766433)))) (.fork (.fork (leaf 4243765) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (.fork (leaf 70926889590849) (leaf 16084282273381965851)) (.fork (leaf 56007327) (leaf 871577492225609516479488327712))))) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 442166977231) (leaf 57842559))) (.fork (.fork (leaf 72022508068867) (leaf 130303738880045)) (.fork (leaf 141304224768221) (leaf 62129454243881)))) (.fork (.fork (leaf 52615184480) (.fork (leaf 42548682827) (leaf 713101823203087120943374598160))) (.fork (.fork (leaf 130306960629837) (leaf 68727329300533)) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939)))))) (.fork (.fork (.fork (.fork (leaf 107211444477955) (.fork (leaf 139104396091565) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 54516201)) (.fork (leaf 72018749857795) (leaf 138005018271867)))) (.fork (.fork (leaf 130303738617901) (.fork (leaf 125908377247941) (leaf 65427854876711))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 41206341687) (leaf 4292977))))) (.fork (.fork (.fork (leaf 141303419363561) (.fork (leaf 57236277) (leaf 59930162339885))) (.fork (.fork (leaf 56318661) (leaf 103915996946589)) (.fork (leaf 4391265) (leaf 689)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 70926621122665) (leaf 475457037097))) (.fork (.fork (leaf 4588029) (leaf 54225993848)) (.fork (leaf 55794309) (leaf 43433863667727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43219853397) (.fork (leaf 440421933773) (leaf 4489677))) (.fork (leaf 66528440279127) (.fork (leaf 138005018599635) (leaf 472101184289)))) (.fork (.fork (leaf 38118957065) (.fork (leaf 34636831121435) (leaf 4538825))) (.fork (.fork (leaf 120409073868827) (leaf 56728311)) (.fork (leaf 46732801187861) (leaf 4399639))))) (.fork (.fork (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 95119231787051))) (.fork (.fork (leaf 137997098901563) (leaf 1247920940039696207939779362936)) (.fork (leaf 58384713) (leaf 139105066770555)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 130307766132963) (leaf 452503003883))) (.fork (.fork (leaf 69825498701911) (leaf 601)) (.fork (leaf 123709890928797) (leaf 911196409186092210184163819568)))))) (.fork (.fork (.fork (.fork (leaf 467537224469) (.fork (leaf 70926621089857) (leaf 67627146567755))) (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 96211495673899) (leaf 113812943986823)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 455724622579) (leaf 25840603766799))) (.fork (.fork (leaf 42817151055) (leaf 1138971334737397541162416439372)) (.fork (leaf 4506097) (leaf 470893077275))))) (.fork (.fork (.fork (leaf 67626072629275) (.fork (leaf 107213323526147) (leaf 4243787))) (.fork (.fork (leaf 28039358603267) (leaf 4227393)) (.fork (leaf 4563499) (leaf 54696447)))) (.fork (.fork (leaf 4260137) (.fork (leaf 132505178579145) (leaf 58384681))) (.fork (.fork (leaf 97318390046765) (leaf 4374829)) (.fork (leaf 1158785629363652716748094996564) (leaf 119311307448517)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51809779796) (.fork (leaf 56630687899719) (leaf 4588005))) (.fork (leaf 55450203) (.fork (leaf 42334217805837) (leaf 42145980485)))) (.fork (.fork (leaf 57285435) (.fork (leaf 4407727) (leaf 4325659))) (.fork (.fork (leaf 56367819) (leaf 124801751244899)) (.fork (leaf 54352341) (leaf 476933612333))))) (.fork (.fork (.fork (leaf 140204578889951) (.fork (leaf 96214717030447) (leaf 70927023808577))) (.fork (.fork (leaf 43756789853) (leaf 94018647187587)) (.fork (leaf 53926305) (leaf 139104664330421)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 4440523) (leaf 48453926946))) (.fork (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288)) (.fork (leaf 4374827) (leaf 137996964618299)))))) (.fork (.fork (.fork (.fork (leaf 58384741) (.fork (leaf 841863304062557166928214507540) (leaf 139105067229307))) (.fork (.fork (leaf 95111044505613) (leaf 1153833264669805403740172337234)) (.fork (leaf 49796268086) (leaf 55531042021381)))) (.fork (.fork (leaf 4506083) (.fork (leaf 4538769) (leaf 55220799))) (.fork (.fork (leaf 134702591025205) (leaf 40132468775)) (.fork (leaf 138003407790235) (leaf 112706183635021))))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 57056031) (leaf 70926889525313))) (.fork (.fork (leaf 85216110829595) (leaf 15940131898786537499)) (.fork (leaf 44964896879) (leaf 66527500754985)))) (.fork (.fork (leaf 55614063) (.fork (leaf 42682916941) (leaf 53565813))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 57465681)) (.fork (leaf 132503030849709) (leaf 67626206978075))))))) (.fork (.fork (.fork (.fork (.fork (leaf 703197093815532109814848192524) (.fork (leaf 16480603444543774819) (leaf 817101480593356629586108497930))) (.fork (.fork (leaf 130307497500845) (leaf 120407060602907)) (.fork (leaf 56548065) (leaf 792339658304644129070137147440)))) (.fork (.fork (leaf 4489697) (.fork (leaf 54663675) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 4276601) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4292909))))) (.fork (.fork (.fork (leaf 51407077454) (.fork (leaf 4473317) (leaf 623))) (.fork (.fork (leaf 53330676293661) (leaf 851768033450251791294590943256)) (.fork (leaf 62125695672361) (leaf 123709622509781)))) (.fork (.fork (leaf 4210971) (.fork (leaf 16516610251866202171) (leaf 42686259806))) (.fork (.fork (leaf 70927023349823) (leaf 113811198697607)) (.fork (leaf 58203051) (leaf 4391295)))))) (.fork (.fork (.fork (.fork (leaf 457201197817) (.fork (leaf 55528894341157) (leaf 4587981))) (.fork (.fork (leaf 136905641205941) (leaf 57662313)) (.fork (leaf 575) (leaf 140203907735727)))) (.fork (.fork (leaf 464852542219) (.fork (leaf 48051224604) (leaf 54430859288579))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 4292907)) (.fork (leaf 137997233119323) (leaf 58384725))))) (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 4522451) (leaf 70926889607261))) (.fork (.fork (leaf 117111747322053) (leaf 61029808365639)) (.fork (leaf 50601672770) (leaf 53332689936415)))) (.fork (.fork (leaf 4972718) (.fork (leaf 139103322218653) (leaf 53330676293663))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4571549)) (.fork (leaf 57105189) (leaf 141304358969569))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416622125) (.fork (leaf 85218258542619) (leaf 68727060930605))) (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 45636067449)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 443643552467) (leaf 58022805))) (.fork (.fork (leaf 4235779) (leaf 4211071)) (.fork (leaf 66527500738601) (leaf 53823291506))))) (.fork (.fork (.fork (leaf 641) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 57613155) (leaf 22541129293829)) (.fork (leaf 132503030833297) (leaf 4432411)))) (.fork (.fork (leaf 4456905) (.fork (leaf 16228415060087103611) (leaf 120406926319643))) (.fork (.fork (leaf 464449839883) (leaf 4325697)) (.fork (leaf 129207986053219) (leaf 448207512287)))))) (.fork (.fork (.fork (.fork (leaf 123709085556881) (.fork (leaf 137997098901619) (leaf 58384693))) (.fork (.fork (leaf 52212482138) (leaf 631)) (.fork (leaf 437334549187) (leaf 68727597867061)))) (.fork (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 4227417) (leaf 76425118900227))) (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 138004481728715) (leaf 124801482776611))))) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 931005867408065628105368862776) (leaf 58399683))) (.fork (.fork (leaf 11545476112387) (leaf 140204578824383)) (.fork (leaf 747768376060085868192602570766) (leaf 70927023611969)))) (.fork (.fork (leaf 136901614297269) (.fork (leaf 67623924883483) (leaf 112711552868493))) (.fork (.fork (leaf 53959077) (leaf 56628540153895)) (.fork (leaf 4211023) (leaf 473577759523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538827) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557))) (.fork (leaf 55073325) (.fork (leaf 935920755438411884356153589818) (leaf 4497955)))) (.fork (.fork (leaf 58384761) (.fork (leaf 140204713140347) (leaf 4243835))) (.fork (.fork (leaf 55530505150469) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593))))) (.fork (.fork (.fork (leaf 4276533) (.fork (leaf 138003407855771) (leaf 4432411))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 70926889525345)) (.fork (leaf 16079778123998781467) (leaf 136905372803273)))) (.fork (.fork (leaf 871577492225609516479488393248) (.fork (leaf 665) (leaf 35738356211759))) (.fork (.fork (leaf 141302345244833) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 52883652708)))))) (.fork (.fork (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 68727329169461))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)) (.fork (leaf 4243763) (leaf 123709622493385)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 16516663028425121947) (leaf 132507057627309))) (.fork (.fork (leaf 56531679) (leaf 4309265)) (.fork (leaf 792339658304644129070137081888) (leaf 54532587))))) (.fork (.fork (.fork (leaf 72019286728707) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 55401045) (leaf 615)) (.fork (leaf 139103053652125) (leaf 35736342732817)))) (.fork (.fork (leaf 4309361) (.fork (leaf 1064700371365736244199323451438) (leaf 35737416605737))) (.fork (.fork (leaf 68726792233005) (leaf 16516627844052246619)) (.fork (leaf 139100905971885) (leaf 124801482793059)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 5014110) (.fork (leaf 54303183) (leaf 4407759))) (.fork (leaf 53331750395977) (.fork (leaf 58186665) (leaf 4301323)))) (.fork (.fork (leaf 54494462076) (.fork (leaf 457066963705) (leaf 645))) (.fork (.fork (leaf 53778831) (leaf 29140078370853)) (.fork (leaf 4506061) (leaf 123705863938193))))) (.fork (.fork (.fork (leaf 57645927) (.fork (leaf 40134925950981) (leaf 68725718556749))) (.fork (.fork (leaf 569) (leaf 4587977)) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 464718308107) (.fork (leaf 46732801122309) (leaf 54876693))) (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928)))))) (.fork (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 70926889607285) (leaf 124808194449539))) (.fork (.fork (leaf 55253571) (leaf 40669405231)) (.fork (leaf 139103322218701) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 35736342749201) (.fork (leaf 57088803) (leaf 66526426865737))) (.fork (.fork (leaf 85216110796811) (leaf 67627146567723)) (.fork (leaf 56171187) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 45501833335) (.fork (leaf 69823350956063) (leaf 443509318355))) (.fork (.fork (leaf 4538785) (leaf 58006419)) (.fork (leaf 4555181) (leaf 4440573)))) (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 639) (leaf 439079592649))) (.fork (.fork (leaf 4342049) (leaf 1138976170883411369896697167948)) (.fork (leaf 4530727) (leaf 53332555767885))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 136904835801289) (leaf 16480616639220310139))) (.fork (.fork (leaf 45631544647683) (leaf 46843117578)) (.fork (leaf 4260161) (leaf 4588001)))) (.fork (.fork (leaf 448073278175) (.fork (leaf 4276521) (leaf 114912724066449))) (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412))))) (.fork (.fork (.fork (leaf 51944013910) (.fork (leaf 131407277777123) (leaf 629))) (.fork (.fork (leaf 53330676293649) (leaf 67627683438675)) (.fork (leaf 822024830477183337389646970892) (leaf 123709622509769)))) (.fork (.fork (leaf 4358529) (.fork (leaf 4342043) (leaf 16228362279233740827))) (.fork (.fork (leaf 138004616012003) (leaf 461765157637)) (.fork (leaf 124802288115811) (leaf 1188499817268446144018875940960)))))) (.fork (.fork (.fork (.fork (leaf 114912858317001) (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777))) (.fork (.fork (leaf 58383297) (leaf 70927023743073)) (.fork (leaf 85214231765019) (leaf 136905372803301)))) (.fork (.fork (leaf 55958169) (.fork (leaf 653) (leaf 67624193450011))) (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 56628003282983) (leaf 134705544077493))))) (.fork (.fork (.fork (leaf 99513654485013) (.fork (leaf 4596271) (leaf 4571547))) (.fork (.fork (leaf 56892171) (leaf 42336097181701)) (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 55056939) (.fork (leaf 137996964552795) (leaf 4456953))) (.fork (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044)) (.fork (leaf 139105067163771) (leaf 95115071070253)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 4555235) (leaf 4571537))) (.fork (leaf 452368769771) (.fork (leaf 599) (leaf 123709890928845)))) (.fork (.fork (leaf 911196409186092209084383756336) (.fork (leaf 4456943) (leaf 53332287332425))) (.fork (.fork (leaf 4210991) (leaf 70926889394241)) (.fork (leaf 85218258313243) (leaf 67627280851043))))) (.fork (.fork (.fork (leaf 15935627749403353115) (.fork (leaf 56138415) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 671) (leaf 53331750412365)) (.fork (leaf 140204444672231) (leaf 473980461859)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4473301) (leaf 455590388467))) (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 4260129) (leaf 1138976170883411369896696709196)))))) (.fork (.fork (.fork (.fork (leaf 4456945) (.fork (leaf 470758843163) (leaf 67626341195803))) (.fork (.fork (leaf 1267728283084220674327277207680) (leaf 136903762026697)) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503)))) (.fork (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 463241732871))) (.fork (.fork (leaf 125909315919971) (leaf 792339655980340863884071403552)) (.fork (leaf 4522465) (leaf 54680061))))) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 58384669) (leaf 4407803))) (.fork (.fork (leaf 4268551) (leaf 56630151028807)) (.fork (leaf 4506085) (leaf 55433817)))) (.fork (.fork (leaf 24740957888517) (.fork (leaf 41877512257) (leaf 1178595087991454503742496538716))) (.fork (.fork (leaf 110510650499207) (leaf 435857973953)) (.fork (leaf 4391281) (leaf 57269049))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737416605713) (.fork (leaf 119311441764553) (leaf 4243739))) (.fork (leaf 16512106102483017787) (.fork (leaf 812149115899509319876720771140) (leaf 56351433)))) (.fork (.fork (leaf 5218911) (.fork (leaf 54335955) (leaf 62128917192781))) (.fork (.fork (leaf 476799378221) (leaf 70927023808625)) (.fork (leaf 136904835915977) (leaf 55827081))))) (.fork (.fork (.fork (leaf 43488321625) (.fork (leaf 440690401997) (leaf 472369652513))) (.fork (.fork (leaf 38655893521) (leaf 114912858317003)) (.fork (leaf 132507191861423) (leaf 48185458718)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 55024167) (leaf 137997233119291))) (.fork (.fork (leaf 4571563) (leaf 140204578398331)) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (leaf 61029808365607) (.fork (leaf 452771472107) (leaf 69825498701855))) (.fork (.fork (leaf 139103053717709) (leaf 4473223)) (.fork (leaf 53002939) (leaf 4227441)))) (.fork (.fork (leaf 467805692693) (.fork (leaf 1064700371882245078263190896686) (leaf 26941189365777))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349)) (.fork (leaf 15935667331822084195) (leaf 460288582399))))) (.fork (.fork (.fork (leaf 138001260044443) (.fork (leaf 4342113) (leaf 681))) (.fork (.fork (leaf 62128917192783) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 4235779)))) (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 53746059))) (.fork (.fork (leaf 54428711542787) (leaf 4424141)) (.fork (leaf 69827109511255) (leaf 68725987057741)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555265) (.fork (leaf 18144022454295) (leaf 4473289))) (.fork (leaf 16223910910703919227) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (leaf 4358465) (.fork (leaf 133606032564323) (leaf 132505178579089))) (.fork (.fork (leaf 137997098901611) (leaf 72022508003331)) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (leaf 4440517) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (.fork (leaf 66528306044981) (leaf 4243789)) (.fork (leaf 1228113899115955196763739390064) (leaf 757673105447744466510940487698)))) (.fork (.fork (leaf 80823165411331) (.fork (leaf 18143888236557) (leaf 62129856897103))) (.fork (.fork (leaf 16512158879041675419) (leaf 138004481728683)) (.fork (leaf 56498907) (leaf 124802288148579)))))) (.fork (.fork (.fork (.fork (leaf 133) (.fork (leaf 70922862583841) (leaf 54483429))) (.fork (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032)) (.fork (leaf 478410187567) (leaf 37933755179011)))) (.fork (.fork (leaf 131403384971311) (.fork (leaf 747768376060085868192602603534) (leaf 70926889590897))) (.fork (.fork (leaf 85216110813211) (leaf 16084264681195659291)) (.fork (leaf 136904835899593) (leaf 55990941))))) (.fork (.fork (.fork (leaf 871577492225609515379708264480) (.fork (leaf 44025258081) (leaf 112711552966797))) (.fork (.fork (leaf 442032743119) (leaf 57826173)) (.fork (leaf 134702322573365) (leaf 134702322065461)))) (.fork (.fork (leaf 466194883345) (.fork (leaf 55530236715013) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4424081) (leaf 451160662759)) (.fork (leaf 95110776053773) (leaf 139105066262651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 58384765) (leaf 70925010083873))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1228113899115955198964373520496)) (.fork (leaf 470624609051) (leaf 97318524526737)))) (.fork (.fork (leaf 4276531) (.fork (leaf 136904298930389) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 16512158879041937563)) (.fork (leaf 817101480593356630685620125706) (leaf 102814874558491))))) (.fork (.fork (.fork (leaf 734096635537178628) (.fork (leaf 4456929) (leaf 72020360470531))) (.fork (.fork (leaf 138004481400955) (leaf 4243757)) (.fork (leaf 1119166712108022117865006071876) (leaf 4440549)))) (.fork (.fork (leaf 55417431) (.fork (leaf 41743278143) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 53188935) (leaf 4334095)) (.fork (leaf 57252663) (leaf 141304224751857)))))) (.fork (.fork (.fork (.fork (leaf 950815326183454880137596502112) (.fork (leaf 120406925860891) (leaf 16512123694669062235))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (.fork (leaf 141304358985967) (leaf 54628696190)) (.fork (leaf 55810695) (leaf 440556167885))))) (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 4538829) (leaf 827006209981051255601953849358))) (.fork (.fork (leaf 139104933028021) (leaf 472235418401)) (.fork (leaf 51132995575837) (leaf 38521659407)))) (.fork (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 140203907735759) (leaf 47782756376))) (.fork (.fork (leaf 54893079) (leaf 132506252353681)) (.fork (leaf 137997233119339) (leaf 4211027))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58384719) (.fork (leaf 4243797) (leaf 140204578791547))) (.fork (leaf 4473299) (.fork (leaf 124808731320451) (leaf 128108474425541)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 452637237995) (leaf 134702322327605))) (.fork (.fork (leaf 69825498701903) (leaf 4972590)) (.fork (leaf 123709890863261) (leaf 53328528793617))))) (.fork (.fork (.fork (leaf 911196409186092210184164016176) (.fork (leaf 4538781) (leaf 467671458581))) (.fork (.fork (leaf 141304358969585) (leaf 26941189365801)) (.fork (leaf 70926084087873) (leaf 62129722662957)))) (.fork (.fork (leaf 460154348287) (.fork (leaf 679) (leaf 96216999387271))) (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (.fork (leaf 62127843434569) (leaf 4571565)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927))) (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 43433863553039) (leaf 42951385169)))) (.fork (.fork (leaf 4374817) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249))) (.fork (.fork (leaf 68725987057749) (leaf 16476112489837125755)) (.fork (leaf 56695539) (leaf 4292929))))) (.fork (.fork (.fork (leaf 127008962797667) (.fork (leaf 54712833) (leaf 4309289))) (.fork (.fork (leaf 132506252353741) (leaf 137997233135739)) (.fork (leaf 58384687) (leaf 4391293)))) (.fork (.fork (leaf 42280214599) (.fork (leaf 4260151) (leaf 4440541))) (.fork (.fork (leaf 67627683438643) (leaf 53332555735117)) (.fork (leaf 141303956250849) (leaf 4391297))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16223858129850556443) (.fork (leaf 138004750229731) (leaf 124801482776643))) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 931005867666333557035696324664) (leaf 478275953455)))) (.fork (.fork (leaf 70927023743041) (.fork (leaf 119311441666247) (leaf 132506789388489))) (.fork (.fork (leaf 55974555) (leaf 67623924949019)) (.fork (leaf 95118293082253) (leaf 441898509007))))) (.fork (.fork (.fork (leaf 1030033819615609698665949691936) (.fork (leaf 57809787) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 78624276406403) (leaf 4506059)) (.fork (leaf 466060649233) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 133605898084451) (.fork (leaf 451026428647) (leaf 137996964552763))) (.fork (.fork (leaf 4473337) (leaf 58384753)) (.fork (leaf 4407723) (leaf 841863304062557166928214507588)))))) (.fork (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 4358523) (leaf 124807791796355))) (.fork (.fork (leaf 65427989127267) (leaf 50064736314)) (.fork (leaf 55237185) (leaf 40266702889)))) (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 4440477) (leaf 57072417))) (.fork (.fork (leaf 66526963769429) (leaf 85216110796819)) (.fork (leaf 56154801) (leaf 45099130993))))) (.fork (.fork (.fork (leaf 35738356146207) (.fork (leaf 443375084243) (leaf 57990033))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 61027123585067)) (.fork (leaf 4522453) (leaf 66528037642341)))) (.fork (.fork (leaf 53286355050) (.fork (leaf 118209782145159) (leaf 55630449))) (.fork (.fork (leaf 438945358537) (leaf 4489713)) (.fork (leaf 67626072694811) (leaf 4243741)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808201775) (.fork (leaf 4211019) (leaf 127008827564131))) (.fork (leaf 4538849) (.fork (leaf 447939044063) (leaf 4227369)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 4555237) (leaf 42334217674757))) (.fork (.fork (leaf 625) (leaf 67627817787491)) (.fork (leaf 141304224686305) (leaf 62126769446957))))) (.fork (.fork (.fork (leaf 136903762043093) (.fork (leaf 4292891) (leaf 461630923525))) (.fork (.fork (leaf 673482905652448238364382052364) (leaf 53331750395921)) (.fork (leaf 58219437) (leaf 140204578889967)))) (.fork (.fork (leaf 70927023808609) (.fork (leaf 457335431929) (leaf 4571575))) (.fork (.fork (leaf 649) (leaf 30239724216359)) (.fork (leaf 827006209981051255601953849414) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (leaf 577) (.fork (leaf 4563499) (leaf 112706183602251))) (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 46734412161093) (leaf 133606435217507)))) (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1247920940039705221737177874552) (leaf 58384737)) (.fork (leaf 97318390292525) (leaf 138005018534011))))) (.fork (.fork (.fork (leaf 97318389293101) (.fork (leaf 125908377215173) (leaf 117110136348821))) (.fork (.fork (leaf 121510330736797) (leaf 4260209)) (.fork (leaf 1064700371882249584611597336622) (leaf 141304358904033)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 86322064891931) (leaf 68726792429613))) (.fork (.fork (leaf 4366867) (leaf 46173003905)) (.fork (leaf 443777786579) (leaf 58039191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4555261) (leaf 66528037642313))) (.fork (.fork (leaf 643) (leaf 53762445)) (.fork (leaf 54429248413699) (leaf 4440525)))) (.fork (.fork (leaf 57629541) (.fork (leaf 53332555702301) (leaf 4465183))) (.fork (.fork (leaf 120406926254107) (leaf 464584073995)) (.fork (leaf 29139004465157) (leaf 47380054034))))) (.fork (.fork (.fork (leaf 4374849) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 132506252353737)) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 58384705) (.fork (leaf 34637770743847) (leaf 1158785629363652716749034913876))) (.fork (.fork (leaf 62129454243913) (leaf 633)) (.fork (leaf 437468783299) (leaf 66528305913909)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 57432909) (leaf 99517815234611))) (.fork (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792)) (.fork (leaf 62129856897071) (leaf 132507057823917)))) (.fork (.fork (leaf 56515293) (.fork (leaf 1105924) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 54499815) (leaf 931005867666333557036501762104)) (.fork (leaf 7129) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 85218258296859) (.fork (leaf 16079760531812474907) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 657) (leaf 53975463)) (.fork (leaf 473711993635) (leaf 138003542139035)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 56924943) (leaf 49259331630))) (.fork (.fork (leaf 4407779) (leaf 4456849)) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973958,984185451737702101558333458,120139825651574157971476,984185451792022408108281878,120139825651606370488344,2432231888811823130,868114404279976009485094940,15575365796859937,127596536662731886642,3961659608259595000986059673652,127596536630518583355,24056914305658166284350,116292382422731106390079,8451416384296620163979120706,8451416384296690532723298396,559878120757257931113495510918467708,126803903128046243974,127596536630519107725,8212023098997335974059544719,4476666848432088471460022194320,36775956625,38386765970,38923702419,43219194004,44830003349,45366939798,49125494935,51273240728,51810177177,52884050074,53420986523,53957922972,54494859421,55568732318,56105668767,56642605216,57179541665,58253414562,59327287459,60401160356,62548906149,64159715494,64696651943,66307461288,66844397737,68992143530,170744811691,965146494499524305850540,968393193514091224862893,971639856499861124911278,1895449268399,1901354979504,1907260625073,8451390126077147916300030149,127989809984170758343,70363060031578063471875343061201,15624128417435873,15575371702440162,1038482444534174224814309,8507328170868614942659023104,8451416384314775299976958219,303476245283290184458277170,974875963039282337255734,7988687628969708264399933754,1761687081275,170726461756,150605435197,123761889599,145238757696,93546141322454630607524528180994954336668687929668,146312433989,121467850038112489799,534159391471102319107960746480341322,118260847290719539532,103009051139467647226189,121467608145554379091,121503834853592469845,244597424051107799771622916636940865891,4586566354429101257452281882572462297462,252573684006177816238196290913606439287,8153984033592630577723019642,8560440773122258826367439231,567244319581955947308330195986780566,2472506591164653257024221392803622107950690947142089,162145490456992729774618452445018295363841306784265581466076,265865153430275555696232120871325012448,148461097441,146850484706,116292382422731106390499,91719977986751634469926901208583196203020626432490,145775432171,157498860015336528884181044815160686994176420736900251810927100,277701725748154898809861156310903255611260867613183]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 202657834324090614509064597971256976850519591775940274459016910600211428945862875337618751991777904673969120398677939957392924421010618855288011466021216277705833090099145133912640774509623850942082021375640438210464183831933776205066817116549891599138482528145717616786079348637880357890859920914591158525122898971868341134413144428449070298739276903925517663941768891703562553277524448469315629731012036857164084477000577633364041768051598232808625339000493216289663876365984099377301217154888713480445482857013063528643121341171315010690299315505572827224512737149499252999313630911256330211536407529552802457139444808270643216165179301499577837074432810205014238866435642534652718573492946755728853041646408277693683276732324331996267202938628006192826777290073892792531916277799780793162526572404248615325511182274744083349097695777104579174698153894871450241034053796805001322261990668991547136641077972989763408116064250893907579934462120844879973003254112263451495698149849764738944460896849867358895199041887361797806625158787090808940072590525279874047395683304636050231980716251362576081919405111675566758187927397066964088153273171700613727839871566338360613200277784225909524801425527436323787062861855002092274889200706867705235923452800291230152296353150448919949860302574864343408574110848274297263772655227034300565631217325675499411993036220818641668384709065919390583702929436696461060167100803373444432919351851380431539150440412429679453651688932252937025556181806529223525173182380133951278368261701635482624250789395193616677103529318897755737277277968260166401918373353818058496258606313352151609211129623582205708709015200580084518945716335714770745141780175744598447167181487625583180544602742849999129221031837468711042575525201460225545493217382909183642044989001868013862365825778550011714549095520941669513045675477085268148345093660357315768309872022220491910703414581295174247399093592856209502108219136886928844455132992392484229692618552788705262987053764373295638595213312361822675081191356631369030483503377978084684807436929036682394347866614213764072361124155242291119934308646675787834993568634711381253833627364931848533638449832770424509103728363016415688998841561419338394230789915916486022773871599658440290344625145404793879714385907154418532725594305642704129344434761607824770566693444649896009871893504810150780177074274255995896029336121438114000469301175457478913119572903016806823011433049723471062695731351605023008679387319489430045290976826495146557329551867546133359110966016727522832596862142814261573612040444830193413179900212282424391563127688522679189829771624454970616975739095443421499453609912539847521614384598078393346239019473520691173310068955402632132531981905488999788562789288099302055087574483022760953313572214517989217523244313013042227782998382923660471955762001069213102306268232330636672898448185730773655004579165346436609384326683199909509932900483406381851575718839811568285874931130440655201132397702298687335277984221514601989886926821608593233526159216506999587789042385960361213558236239437530492830843783427835470424380959190869220682098703437856737260230782247569129868490)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [351622767633268159673724744641496312184654791765452557264622652487514060889905303860122275,1840079803044,15324652449206964,1797660381879,15320253865824953,145237709508,311057201673539447808240220712296157901,148997968590,126769088193474859728,133427401426,1846523040467,121503641340619854550,1834710438615,15223485031092960,3070233959825051595825392325345,1786386158306,337644682622688423273093138116352283363,121467801659600868068,15421421283807974,123125328636371276524,15131114779874029,8318411522332272346358092532,119089606531404501749,126764729727234609910,38682501290526603175637321275183071092642556,4721985020816235739213540194724495856384,3268289863133344097525284803329,730416145139295392617681729139864373028979547398476546,70581075010332554258768285504262,567179788214572678761046820105851666,147386045203,3693336544184603413,4615343940339763719919879951126,123954087878666982171,15025548778312476,5070913132336882697309108835111,147386438443,122296565148254540591,127161046494980150065,1051739115552189626389298,8398524109233535368553403187,8345329897430965788102202164,126372767029025149749,8371927150906203168004215606,984921800463308153787191,994661897507008910824248,27585295333006009325259093646644025,305740289611161949215212099532488086331,38682441475266792854423040603865357403099973,128386126751916299096,8451413137669663191098037083,125911339869,38944454999495923014058473184826212,1041729071504341245629287,121503834854666343273,126764681347112178538,123918058929422537580,8451413137669733559842214766,244591987909763624186192053007472300911,127161042247548441456,3367337155829698736964179202929,90989004122520579011160741663113041916900956967796,69235813985132034476676201386878,20402606978,8533844405090736984523903875,1870148244356,41945271053836209382297112546186118,69235813985132070505473220350856,3268289863133308068728265839497,70581075010332608579074835452813,225985960004830868458990729612585735054,15623750214062993,69235813991036703948119510979485,4736615763168766612058005986942802564000,4692738435204877347167925724912848835489,65443336313469040970208368497571,14730843690865572,135576196005,141476008870,69235815202176403069772645077928,69235818830280045900932190639019,549169008486529847832570688017601462,147387618231,14590089022247864,43893531317140859200334999466349498,15623756119839675,329669233399475295934678516137870136255,334986226591506927531424716490396046273,46710264770,148457952195,14827588903343044,127596536656289436617,127596536630517535694,1038482426519775446143953,2635308834400125780231226743732519950226387,196735561082546016637584678490133959638,7959590915459459534018417623,36997412994932236559293698757727194,1798197318619,1785849222108,142011306973,1051739561584473791108062,301819652241779611036573086726936753138317759472,4646336825053666954309271387596708221938,1864239780854,69233898809041556673746425680895]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 20254184383992077086478559918297033601891877391803878928594307488910294233689811446997236024598453902677683702531794071512610159021635338353034099348619023471435580757669766944880758567840976791767704717318893554203571118386020931501067872102695936274124928630201032576737440600668861930523366322107535589345259214350790659210049526215052513764517580334310136420621653590291518944322533448970906532343145141986350143074430629735352663922663898963693211556591091924024611246712981466154877517363807821069775280868010783726591749704814072876877217868751055838790399803867884386184832620404864736307886235651055932869375609907387352980207680990615181631515767584436768976016402886771893443995260241768036175567899791056613170416924596129237226999096417177591710395005625726194362861364618577805681469088786573111430775524822217136006553891807699935264834361983862714903910561253309250458116869981417740266379569146536526101687819199700670245353575134427393403272900115124965146371230554287914205146176548982264006739233990244047356874644022587175342494123380858560234267879186933353325375941771826071337562848322848070669835560638797985878243365363514006631140865152565753033959940985771243101662295920659096468207432090489126383991023674253288045075110129415977603166150491640092598575875855387291770638465297691759686613922433876236027158849497431019734388378444130955256678199641171464319572051683925644563792000725350257648585110850183753349280237802132777048912545732789915673213570032943067137310520987485631214512309645257995154255463042428085773498909130295304986588217360864276519702135297936248044928622838394206400939306829450782497811571517519563883324623515187757733974460009215059063690924881357200490707586576951602707121762596189569953462186085727479652714130026859343660314619541282319818593587284808561414723321998711703137124108545943548585300492212274081169184386315976991564621640999535948469267029638969356046219321481229421663458919925002221748997574851437403954976038371925035365843219530808697134288676572153198126353735250254529234136027097699417345959353699418818261227707557261250650158802785248726644840532894155691019111843331033720324354417339142353626750660110210046564645376883554569544085318869635827231756550949669086913288299932124988235062695922967831282441171144499457821223483842733289356213538329826540886217710438190546195478477134128333755467250844992552454265023728693239112837199491803096351314044278308253022035885928115430641675605590193101643448289278548187289459686682046013733777184281768109296220422411629213854315873659511251602276488270376850425494730230055134123368039110485754617218290687829885598698456370804334589086808243219165082465749090590793227618707860722929711627682815131282305215268450438844106261224815643368392985540904549290724713536934481693329758285826623608945774617546263694052291530936686255201287869796882287948091630853633446422706203547330639600389697289665964283210739795970178548912322454832236607983045903012744503284570376321128022005527346164965033904878257553732340628254654632720505667808952079285903923511141526631868284849028928039211466753093712273357173762974706732039220148667544035491146374018719333009341392503294213368963538969722618241)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1845984662535,1038482372476579113145352,1845986104330,1857798706187,140938351631,889037297704418389391958189887704391847960917907411993,42269611266746657269405941041075227,2852329912262680086762054226980,1031694024579704590013479,133425566761,1393956765705762571727413052665206011335727,99063206976,30506011840789485154589468643824715,7932994252280032512285185102,3803107770711970567280909096015,8451637450077511537241461843,8507248037779784481425691744,2432231873779438689,2432231880221889634,128386078372599272554,418950548578549066514954312024746916326587779831769598940271990308477683968476446823573,410815622592353826030479065289923430905022701193238764695030025842696022274179636237463,8318655609919902329097786528,283144549279841255679351079270186554538,412090499052878507155835473098426982523868242769058108767100102117190317311999390880950,4338039321449963725856814863543,3961699507091521129016755229882,3169280043743052467044669723837,123918058931033347263,4912455596463784758257938601152,303472702211391326654403781,303467979844908465599124682,69235813991036703948121926898891,8451637449356935600889205964,38682441475266792854423040459743572257477837,24015571421209230546577961925252303,29857420400348812579478538015904976,27585869709377320450984302746440915,3723878398533908730527935632596,40891873363221060489675868710016213,37970849813664483375029323816408278,29857420399141067405525622757692631,24015403004543931401038843736167640,25962752096817538851017280993006809,3961659608259324778411347678426,4912437462133768681051288769755,4516285764802221305012859180252,3307908780684086572792720856286,3307908780684086572792722691295,2693854246634682870958395888865,3644650234838908665829292250339,3248480404358026903089244673252,3486193907448908483640414967013,3486193907448872446047302980838,3644650234838872628229737813223,3644650234838908665822849799400,3723878398533908756916214699241,3723869935610413541557664486634,3367337155829698736967937299691,3486193907448908483642562450668,3486193907448908483642564023533,3486193907448908474844321944814,4120135278462438794663798772975,4991683760158784831759117456624,3723878398533908756920509666545,4516285765982939033117445461234,4516285765982939033116906624243,4753999269073784576075503768820,4753999269073820604872522732789,4635142517454610866992379991286,4635142517454556817199781778680,3406956073380423191234962265337,3961659608259595000986596676858,3961659605898141536976525071611,4575694797429831507103957062909,4753999269073820613668615755006,4753999269073820613670764811519,4912455596463820795857493038336,4912455596463820787054957565185,4912455596463820795857494086914,4912455596463820795851050587395,3367337155829644687171580990725,27585315112239720600590357585597702,4753961791930654664802059719943,11107018054345552226680508951688139331301643530,28558900489821458297975682028311819,8451637450077511537240413455,1810011362577,1810548299026,1834173502739,1881960846612,1894310384917,44785719597174923942692205560665366,44786076203709068153779755927016727,42999599746691952033254819246707992,42837340469862738669863241236419865,42512821916204311943080085215843610,4736716538984698386314485026486460224795,578212002633638396551788109022762268,42513000181990477314493308056507677,578212081861802091551879200240178462,4736724327786591513479189408769348867359,356253467677401254324693241615473317152,356253467677403672176368504069425141025,146312172834,146312369443,146312959268,44218049870799285927118155486926118,7932993661984222152505791787,118260847289645667629,139865724206,139865789743,139866051888,346276468907121258113210306380482090290,42269433000960491897992718200411444,42269690494910352269497032258491702,42269789607494636109080268566762808,138791064889,138792244538,138791982395,138792113468,41944914447302065171209562179835198,343625801717446971383782336996761867584,43893650181148394655126076870432066,150606681411,45515886342906384077954306606961989,45516064608692549449367529447626055,142549751112,142551848265,43081085991640702926038158618203467,144159315276,144160363853,43567685481380364176538565123380559,147386373456,44542132587345121000604190248211794,148459918675,148459853140,44867086978116139380684467528078678,148998493527,45029286778204909359192795416761689,45029346254945352744076045538366811,140940973404,42594209048568778996280188279067998,142012093791,142014453088,125539552712201344354,126332283006326478179,69235813992955435547764557419878,4540659061093899156259348654861238506856,558093268712135992523297119877666154,127989809983096886635,8615846824533484254498002284,118693294010553800045,123125280256248845679,36843219267795729181776880734129774940722547,554523564621892117937061686239761781,554523564621893003380777224298435959,37202557447264359055945085551459665806038394,4599146553241926917587386729298084861308,124710789224084608381,125539504332078912895,4586521565243464228630873813984763254146,125503519518209742211,125539552713275217284,4601143073207005451210001295472451392903,4586521565253371375722615702271308928394,127125013299914675596,127989761602974455181,8533633080181671171888518543,532536491686423936230713128579601810,7938768968997167688187647381,119053577583770801559,119089610778836276633,120710959421247788442,536106255205042070841282010762286491,7991968198422224904444122525,8094992968439539440703083935,120674974607915554209,120711007802981029283,543652193074331871110774166021543333,36472992052585609469737219363277668569781673,3049092192575986951805936803254530428999083,2967424424514961720574726897470906058249646,2989202495997901782236382872346539223782833,3010980567480841843898038847222172389316020,3021869603222311874728866834659988972082615,4476666850645913939685159310777,27422946905149826026989548906583484,304413576891686011279253352534727824831,3961699507091521096030601090497,40080557174451183692190109838808515,3169205089899514502266808702404,3169281252668908119269104424389,3169281252668908119266956416454,3169281252668872081673844430279,38620203875945421084130078857467337,26773998937976215624573411356120522,26773998937976510772478590708946379,4912454387537766925862673225165,3016409130152912936394855333744603726452175,3005544026357473576047363135114132470994385,3049100169323353699370675084865398802060755,2853042352466778826667104043907208446285269,38803229741518084215638617454737763683702231,2967432401262328468139465179081774431311322,2836714115766636157919455234969257122534877,3054520755248058044302753289776961766135264,2923821084786334027067485962253016234268131,3021877579969678622293605116270857345144294,2858492187249576219581111209844890288068073,1366734175297402195261932015607700364072427,25962128094038380849515685307487725,730414683503842707470013374334550686873569741094622703,730416145139295399929084812394907570286338637953078769,6277775275733387951605949695092331403087179853724161775091,8615847119627069160855279092,1051739150345100409542134,659893331653958006471979160826178525357322985371863069931754395128,2447661063330048512720323292452462393105861922887162,35868588754071677656092081764140668491503099,64551319513739737086338862781948,1048517491344462476842493,69909253375505328485190044751359]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 25448164459164464338658329551275982344366142365879106639791185703391927623705440409778458670634132726651626062481975683283716767623493228647825907265552407485438567470832182534143952232828402617176771694703163705742736377380973452451981780253658885991478939363808584311079894373122253913152604148185364017228576581818889910337447037615334829722047094019033889377767246114202397697801552286819005928763671638862858015648127092074613282381371766473852907964671702750750881631267988197311916771530024265526139887431342222381218469158969840045916715637662817183039321696732918108804949429159951403852247409943944850474222807651416558606407333646536474198443938706813524340872787639477346517878000113165001725639861695706690250409733888269402177268048876192557205478841781947903474407295632756109961858953203866994101929156901876426663208926678125032838457605972203149904448223213510465559810220020033470489984900717649279396590308432813593812000028630101064882258427217020324763733141308897679348319787070885253791066070947509847482759639819863255849410445321244343711271510933207876234608313942137637058765913377755052667750343875086969869536401711207528519147137833314673117550597559021037398086278359441214186826224270451238505868090965000828168120521653383966449240533689981880652716802608617055904172400821414466022613078458147655830099722357627697713748971954645277928689542994985188202517149992619224100796393702456687332809895226537835366796937234296965327363746005097454848467281476531897005546543528879915307442627500466161003158126694223685391122965136115379758001630856972737508190055444965183052675336459726628645734570401867104622558428406944933399482453905144383651698066800101332573448789222941597856823880348667493312871287433191826677771705259600545108459644971075623432205694323073119943638496703608551076656123154087640348033301527670931224267351672528763817060089159369000606547176188778737934993949329353178924638702524191699686394739264871148173442597326039977994852716850600989107402936271956917182013187849230879078957722766023442887568638345948989253274192232289521684771010430340977574935803272837068292466785420955457322471865123480456570178655875988523861645892764713562273536157141265408590017220935570868827723842362561676577216263687539095982722915961730113889656657602194173666265315676100909799880466958868942295716288767014641126907886411885651569092698462196012396688579728248465188141755126122839677611019532196582452072357159506508048445616135588578150627029893872433303765619216676020566728284243045852843723349935547699513591947613164266188388721882233096200083216727496322603713789487302380813436610372338563343392214481677814142571157930781161005665439748291727176736819474197196426402138887471204384638583971422762797070297633639334370119099997410633482618380125389879060563033171437658391089580081104992989012856639834152407108805338206150338293241866957706046391852860845371995717547512643400672988044683211728607327898148678276712956669693211240178313485217516717084824496011687747572922961394778508456342849603440609777681688557045381195805811268589100375719011750741737236113509430313830108663732776171695781569813032729956745927825549259722755461050807609473668377809111878205595054391073888568612974838991906975213407534534670795055836428459947719711213976481451894258620397630868619942185300121846529796371290076285092478158984737277700928054440635830323530980496758510243719999894369420312404229898730632582567124686202389363969861265579609702151807163306594878689059180020249839404699456169212006227357601068819563514812183269179267049622468848592490174734813131306841416264655308271118164503536864959612492408317182678526050985703587741134620761024403665230779832778734947163677637516882236470008557341958034375853812548631967622775485990175504)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [8533844406189608695457748481,69691375927705657841269740213774,8207183557138646914501285391,35988370805846098841892148869024341557351955,35988368147146718356816584043136971951937046,1051738321682768973370910,4601143073207005451210001302069521159718,8615847119681389467405227561,4269898485921682986,317876058045839865010221306329915910777189340715,420104008233308093150812742531923380677406708892473422536620660968519147497214762391087,565232676908339335781865885956937291,35977481770104668449321686449263716264416862,2415138681991098912189890155286000666163457091016287,1051739150345117590460001,346273872907291947653019630327359215216,28558900526089675608296515823441521,306770205321711467354803376504528582997715293810,1017796322570415821774348220733730021187127873902843507,302800885030518934490425875743902335055289292416,35988370805846138455973406001193139403069057,40242687687381390667784776989447823,559878120758468183801602772959041173,7988605135130210634211366551,1393962083591657975272665940582864705296025,25962752021863400093087530986477210,559878120776602071095822210579633819,8425041082045989695397926556,3010980567156293577258751758876491555903134,8424816769656296485252339359,8478009210553350222332925602,1038482426519775445096101,112692685562221422453917425194896618833640752834509375247128234,406808868002138259996972011615031077061784405794997263995734098947488876310687301867190,70581019603985004606715928286905,38433049060240605369754839687480049205778109,1041729107541934894618302,25962752021863399930935949873092288,534546619115390933992235931892717252,1048517509358860717889221,69909257002875335211928843458247,2415424210763712664900197061251545480655434357511881,576495772315336434556851234006439626,8507248038050211569595913933,25962752021863400093065538874382030,65252272841234244872074148288208,8507248038050141200851736274,8533844848983537250784548566,37402942344762236603158800780400343,27585225986601521151303505958016728,960849641933432878876581883946120675727643201126766305,3442878251296545275259377629347400955098517548556328610465579701624239406842051367056545509,8533844848983537250785597159,37212347225488673046169250783704547504428777,4565774347430590352562120300266,8316000163838534174168815339,766329989535126038794415965960668622566054288566359789,319035490701515105785146853529234708206,38803181886794910105484822425181280501864177,570911811031784087796875900380321525,38803245692984348953716414922621553858746105,3054520757844285717449159781271941956867834,2967432401262328474184832146917868686907132,570911751599765191739505286534174463,343615903852027070285589506895770359553,70581019603985004606720223254276,27098418445551757512288463173424903,70581019604872646338391249360651,3971621166606895749334604191500,11419293827322253826093745420911149172354455309,2918428407213271075427886747050595870742286,25962752021863400093069937994635023,38944762043685252480997029288187665,27292332852844110254989355410204381769598970409857484025805937718914263803730602626988908844819,4480842665468640137485133637883992839958,7879799745329557749259933463,3169243775968500065764688533273,1048517509090578805069596,2463369306480567638752617744033193502440735010559782,302755973175350010536843457130348883023176505132,4480840393809050340777738044568452044595,36957516254484893875603080037678692513716021,3021869602897763608088399082635996689438519,8589250751613829999698679616,8615833542823565050775148368,7991961705168310958681954131,9590436695133930672463180956031398466312935254,123125231877737224023,25962445012733657318779356003669849,165902394058071233633460160465979697367291118053718455588712,8451637450077722649916708739,196734181413226304626873256484921448324,69909260629505039908664060516230,21128776455212704678148909593861314314544739547270780811,2529139779431558650835153105466501554074194007922575,22068054008985275126069263197411231,5496745160676468170803675404199,302790409756199321492485614132236201803345139627,171016477228976841759180617838366397257465014097838,25962128094038380705393895866406833,343615903852027069252409709181450131379,32453915545923812704590622852650932,32453915510864815857366645963200437,29856974723800339592255804840253367,285804384960600704945160139231764879289,8153971047084802686198683578,212681753346362414738586816931815200700,2579199288339713026758921670122583738794698483963839,37484091779335958738682413620369346,1611646414705067259925906772037199222577091,25962128094038380849513485747361732,4736712157835671195200899325692905658309,40242836246231324739686424162867142,2967430406040942752696154964602677319800775,32453885830526723620927572768200649,578199712603116866558250497722914762,68297883191452541133802219690258592717845600927767585813010379,23907765511891116649876232979150062147293583308,70581019603987148333339675498448,38803245693227757678416944285591501492623313,1431553170091154088433103785587275896498394206907910037503514583,3971621164245460279932369246168,578198365717096877491844785788262361,8615837084598515163938789338,225106380317377086400359280705582511100171912310737127895409871754680184693698443633139422723151852,52814786322683773665310521218545526385104230834909498795836971277978606723146029037,2510084923373220425679951425082609582053358,1404068271352890699092632706697811242206987212606355493947021296,1413308165107379893176998988728772927171489879820606552750004211,11023285452742409648699751101144280699209663108771892466180308441083,2432231875926923260,8451637450077652281172531197,69016072384049829733323103901695]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1434483680794751852607675527511844002623113214158741343148902003623757488493538129479904239684695853091905237629241745339314025804061692498879671578011490882820176760647177871102648231202659244919901806013240398071375344405569800186605583790776309433102722841703881658715850534617668762889602093057481951206320952566927805287231181102831408606210039514325152016683800240027464926963277310233652601845861673520424927402589411549554004229925756465785164024111804473025926938939066825577712497004320403480156663791733882115480833217705102169435650155842858306707118726785523809655484863797980165051174303367212423015815137833652509801907246279403100363958759632653252395797099060163803276306891091683691797459668072274131340005837998425530052253358082683537528547630234354063853278105561692661049095439367189870184218223956459595953780773628350285660237627304901783048920027757083701053159925772380114211076193651134633478391977763616770717982015390681161319208902492927230166050160941917173256431465747208917818475688001956477150612735264610967718312643386451658097180680207577183832117850645651742094897263008582825178163914535206368506720966312989500509252197856189814661010239699865236713777436281968424417928201361686502904758498480766613477646296994449102168154730286524252160349516950577146739537924849333275600098757159491481259079000426254872827285870238424187974337947625007730081373237701578850251210846404366001887029251668857337011338168809783281787130986206766070682301564701439193340950585716016027732888442197720402038774484596947478199730842891377109448219238763163761810965480874471900154543363485763925527873601899301266084094293444631419989583560545745185835693527279204322949044715920175853876837857092035432314236749052107200216004356418821743282820044284029853963872996463311495103178279567735053503885565379627891523066697940651779078155810746477908431644681744806995360070841978748686947571744647193942399337153726354622211466885869935422417664255790466153706952499587591385577874158698487949682286764162880298027825057242736046496925841953953006477829159681780264238110052870821732566007276248462088206873960554340146608852374308947751820608237450984053373876056614139098061163482243079233030931721864021481996685599157232729428031833226509918473061177076632932202543763841961530648795608035895336256790790853946888613538975942338092410158046705224072305098426248117676254786764200397630509138350896619791045832522679787421262802478789932656620500473982753668244538533845862791974257007301605567047527413487818965534609209570102859277752815411378862137462440142305622336368515294625461451419516932562096720820250696850902019999470072459319217158378909222128846625966365873247995534194261597726796599899399934304843748555178370332938735034558870585502430207081812768248693068540810566718288755002026552636429175667325921201784012944820200385775025436501803028317965940135433298543705335407628048623494077593442326081651283544572310440370298008856875152038555694155216817569814320963865430505870260243442816331922974187040883134741455951961061229158963495464618075358269466035478748519864147460723228034093406575292523254261177146461872420335667230939571579784836301836535809010627393634900871553622712896857568327757543308621849822629999225397397199514738036760794001120852623497035538893704972965963945448628329203023709358033691142518403860997318185778924731690250398660578624756342648211373507596604766422716)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [559878120757253355600389289494288385,49659285644792268044642050183972158588876066539025113150926358881070157344261904397,26844184938050523304247512782342827850823944549157313884185881620046087211261609351267490043935,3487245773196960270169753153654438693246275245385583001980475639672838597517259790612535340,302755973175350010536844669007719831340289464368,570896480361783624690214555511232563,200602295933807877158779142698305857785722914379830,93547211823567016050057733042921903520351226271802,244591987919657471765626490882205587516,4736722380605930410362078749169836005438,29031961576633865139561458855902738035836891009546142155629385733982892961878099992738130925636,2504645057800341886315318076258040196667463,68632568461408750506829392701135964318714874476772572949617751496857079901277182783373482211231766640,32453915510862602248077800548440222,658570184945358283388359509822036546086384859497273507,69909257002873137182631265867962,129519016080192154264170429545884461426483316980566501294523275445091469872792644023996695791796989244255344833,69909253371225737901083247810837,90988691901198763840966729332229237421823895902526,29856974723800339790471362243762496,3367343201196612512266693286232,4605853702847736339332751392895519870008874381420604466448488250959047125398559545962024239009650120436324730,67572543210183723021611679057443939422240538946559299424693340463749747081803671852020086191177411840686200651336739035627,2521466896135075062695689343867439253848588708321772,178011137857627325323417942800531732249202631507844866629253368924298177013955371551140155921326944377259077488830530846805835287094061849621129435647]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 140810565463429472524656419005697629903316427281884763491902545662452486889190864752921729363600663931561919742573850819216248395831875133446666402160908238506638795939704638762271899825112544825450013125671782308759587539274556553816131032237975185717711156766532663327785545488876207399783205690222270657639045700270600151085082326811518818269416877050766931953363781788009951889450261986210854265883334357211675483765887611811574082101054083466546061392898980076323473592075358740701331769759586363795830869874156331787843266995872876538553908955510453500001777888457894359518612488396619277486655804182001921477655203836516381858064619557974457428807563847436952541987862630778927903215706756394313887759907616907876929544838867839202788268613894627084471496368916404329821993862961761113443015618099058500306014020613481225133753200464703827462139615247350801559950221351747769970426392630191747742121662562756716289150388604770366346675395121164802156362069996026656400373672310618000696973192950901971911587286379466458508495389133711071141934016950495845099538222555636720170214948595633785703452956945693223477473510971604737607174318395418510481415812880777843575096333523925012757213167493197529333828470193457388624932382188103151962473407738379497202197878748806662962668736816951959704983533682510871508626790738559591286513879706792721274722807359952513307185639537286513380261328340562521691845932553084109235699570541381834707328796521164472636165795431384254025913714438863293465761456630447120162589548197200512188930206195856416962186194685048207395996308437683976095896509806195131445291313928596677316801801220225718905460943886329076872227841069518078786060948717459029838891595641658208673926484733891089253955638331861818746257991992876752274775090294324674269316090257678209752308582115871879081402305931622727288224799515129666082917701258399765244776049040127092899774432492974145246533903443331366747662634179694177648786078137605503121833162555416265744256283991118282604322251082540905090618723218444159978114282387408503662583507129182908691393100929702731656245324970095508122870644334028945159573934400271919422661634879279168922467896092880972959212940081964437001662487088204840227344605175266552185007056483586100126270061056464213146138721467585321096812562316825653208800949558475368897758902688675473810517916050066803646614177008142379454705349807949725363766000360902263841938453805996508180484289245811530495918335311889036771154489791577737429491256506313565989533095264365854641291055319351154029576361380997814337366758118145738980128901748616514787940388552882340278554327343860045161350979775812315995049129874543971445479401869508014338897490333537125050845222939837395762449564234443862951972293884664635213767991281166090821830634617357993668278955748394854922026265379068597677301735532449935956867142242871695651236041419468743661617511847812105504640922554308)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [24015403004544226639020414756756363,40242836246230734317731287641004949,367550365178822037176870511019734178710,24309140885626566414948164072607541318466509719,235560343017578990474112616449348544455489456076435575142610913523477035245455296146901222916463513,3287819155396635826776075018233332460493623673143667405212799058001939817782483873123376026,127864243396848883774450464308687684667934792101069841545237541509294914739120471829608244295226745603840121755,5457333041481934336442048033229959769934586271371587061083945486864282249505284008641726634262331460944644849104186350492,5568289090930981189903825810151964186409690817157217758900887881090638202013820153723469208036087383389156313524890344349,219106567874039545627497491573138863710973739550812970550520601628484214041114584050248899677494174,679722338041307130438523467726224603815766665427494298369291878722022279861232809438360022193236512778099983755877279,690804152284043077716976947754389995198445342097312705244652336241966389109466399922820284577422895302076847878151072,29031961576633761360899823451694499995793221603954529558929884739739257720183933262045166803873,234826097472986531160469754453541996419801134716673832700528257084448117418515523822295934981741474,1037271317134167058124600918303285592148010294468023667340837844205445337391494860195413533724744367243339212364707,126620033829580870747485512751862366965222983530504152149052988378738667771142847543575406852657669675008760743,1782344312356629639215317564066184458826825170419246967852188235555225078265474413581209193819154783144,217571327191971391505776069832297907571633931935943233380394071722563079248215495904229168991280041,1037271317131926493163401320463256510179106681081890014405041988008984160047873648419901372224425426133510143450028,588906808034479311409172006423290517380915926990954361974101726606713559377002827728489045449022531444420151630039900800261037,1057684739227219692666800733613603969194059947882535014606378812677376310197531613071256411026333465546639800376238,38803229741923663077021279180273104057441206,570911811031785120832593610996784057,4736712157835671195938823138435496549308,217571327191971391505776069721829498128603045675369126372121165472861993613209748654919895677508541,25962742186043669650287306751777726,308732883207465089526750682765104976588141861823,310695348784935784363205825973098032400668138432,1948523903600280495958366430160551760200648308531001957464090140055340338188551039499067179593365560258,15960489939534862542105293699961726886506431790542716938304844929554216318407535804873475182218722966346697,1037271335533670115115262508032673927017780039237343076645459765048335208298334070801150403910839791984301918231504,35992595757355279197165471851247510325664722,2744207168724452118981776836178777470573523,1038482426398829167844308,536106215588545913621206647657569238,362235157135993127840170233060392803287,2918428407213271075423311684266952985320408,25962752021863400093087530717977561,3307912407904249249048401255386,11107018054345552196965109353937325662500133851,20771574463036098655009667813743580,93546141300674565282521480219808181465582796643293,1393962083348150193603015755314243567000542,1377628529735974857917716623284116271832031,22168329246234793880478366747381064582032956384,766329989713548333936273156139200610728415509485558753,126764632968600558562,69017936546041208619382311558115,4536115777825355249546074102757,26773998929513734887185240662580199,26773998929514030035090420015406057,2836714115766487605114740989320873648430059,2858492187249576273982920702521973240077293,2853042352466709502024904062596416368909295,2923821084786264702425285980942224156892145,25962445012733657318779355735170034,20771574463036098654976681659603956,1017796328190263517451947214265233930009062609401256950,80553385211664795711911521978771629424676099982355438952160248,7282993559238183858622937649354226679602483256665634577401,960859507292541320435064824582874571039708229999107067,64551319513739737136914518612989,24665952812126450893228683673956215909283634175]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 262789601008799579849797423256639762573906016558184463370863516414514030740213377049734080892780562090915290425403952219543082943013611938406614543758531554096346674600402967561692941611554213703827541877549514958294680332466327187406860342769915904315383947573292316937263009004904672917254297224389880372733500247052524030370985254007754194710016902114487550711021622028277846810694296359333965577637264919974645924185663557499340681321297665817641688508062052548418391229353027993165802811501224175683089671155423734743977786879419688879753291834141480972049367494157101761659951619561181810495882625408533332223711234338533147939029718577337799872549309321495391144858913739918863040681942262522056700149813850682641049098541991504658603398836432719598091552207758353810396811624751430729304395291567822314198228481816162649975985194414089761643466283687881041711942521291215051861676371390476529655347459647709165810072609671405531282711634491523248302817319762515635649087188018066883450067987929545687478116109967562187021084381563687746142338669460881792128878331258801625054484079227274555347003259553779068096711204965315658624497027305913842700460415511783551430635393215142995136367605540950703370861172748115493435228090867396398892755193717764310394033090064588166218884161061576710953779546514939195266224668254914894744014024398313452573741645101951556511363651964341118356081620062242749568942398449749028878191104847184753465445906351716443878331261443852725931112623644243623076714655684086058412390959729300141635164045993141034372272354505137940340039178580579277785788070999303887452950041149829786518216502352098427646118850495582384665192975015799262142210629981358425128349505255857852325812529315702320635742811801525904144671790319137114766173189943152356139568026990663510108787026996017660411786620148485169135413083307723511710743684752731368936095898221748975361710998013116481762213976604828001547229144065336685388488304235500335053138892388574617526135927651405074061019525729046968662291568812110676526740747710743732903211087540384056505939858420552733807778196019754283397077330245667220388920651616214405420684252800172247622493124454616413415158862879210684020853712999623838036008730215413974466961038623381992729773731197770452365481824050089556225353373950770144455760215796355384816248247572930947551373431602457265518663222170029413133184288211180327073104201328226746743802482478865181101254941349313968687577625301329631711045415079429961851913260389709115779414265703033300973057155724310279258347881659915422752419718927462569040724363265898273753990567973534956199152970918082717435296967712293906356088935330586859349230240563553560821762819933712660890205038304812414649277037059503498772459668089142775948626441424559218182029635409539767082235565359162402203121220250749703386948214211618094274092521422818175717579390890863277931363893620262639331134811403247381240598017298232752908097867651855095529604067349215230168350369737854333695559763786361833914664)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [583368870561051271596843983464120227555599880258583263772073241881440500191519774671039418105131105004210838108175792469023745,28558900521253972311823613499907075,24621389435347596529836554104179475899935202309,199140794345482287699634967885259408577796373584904,32453915541088109462127916481747977,11247115250914162647683780910465910650196895741791099633777140079629,8533844848983805534306933775,69610099753559527208749090040199864105787396140567035864655443732129157399814222977868662748864755422804325427034290494482,1431386218105291706765978582595404745970578248447681863794924563,1948302027946924211423557647280823397974743952647782020388323609237600746390715134770299235628325379135,235587985600253758577991359036738699950456312063441727254708175406338949991731520099116931998653509,29031961577119591648167580629524660380887095184415564739624569422264634266595838115561808698712,29031961576633761360899823451694499995793221605416209645778518868808198161958347219859478256989,81210061156642115520382342196805927533935303886835703234934555573547696799547210316664527828453268830,40242836246231619959664596086070623,532536452062671272541618500169473377,1948301961189188159215324865781624125287660444450255556951456451170631868931297812008254899294000225640,2415141491906775321844655103339461318048861518929262,1905377165678647938399948522331305955736178101713374025940521605796042177783827093616985509902619352433,1948302061325807656733942510928649719040659537709336212566481832342986756411993305594016733712080805235,237829833321792819233317579328443510629332539307256321191427027198523762645383663864902458120707445,94845505443688367438167685712878246776619397332748174100107260583845238,123753438294503163704437926937566862146687707928987111037920467243361606853415859713982517785093614399956032888,69610099754762219599950530903227540688996697723719590937440528056706366156839990765846555568645705184159604261399101021563,126767874299082415489,35988368147227877716673056966877318045867395,129130254632875436713298592909284082933000690106157364770633655930309136228593010989730684241900365569555799429,413067447188578426764016103913234512177281575639284958218860731782,28754924684763060360609450250164617243101740243705023905580709841426272374458409635909506014599,3451289536471482928016542695110689314780562723915025452222925176151441,28272963882774388146311525066211836225099774730201312230380533306249551250,69691375927707477293315879181719,1041729053478947349437851,413070460516179464336947388698223276944048704728195189635966672287,15962307818293497822891423574261416328259478789963201768266826741659145837927465528819070691708933291220384,25962752060549764262558614005194146,2432095533800725923,2432033963297250724,3049084216640055236460821452539610069573030,24665990920427745792970289903944241071243271595,2967427747260402916223941404964564476468653,130748331338362365249451994982637937384332266857075723287078680264831121089608339098386620238696850829932076490,745384844908838507618057089486756044506302605077618123,1948302161446124899777541536009552372224659352370610931772125467253101568086582876853061982339735854542,8774371986013097950056048646849769448216362060534840857258901893700864639106288728333756742725249136626453697911692766,329669233399483757972621903179025915361,2967430405716394486055687212578685037157859,2464100057408126105757694835678389121619309931634148,24309140885626566414948165253199162035877813733,117296702050541110955075405294264974621119327870442,130762974796049210251064409114084271017852148653644326792263636960418605182575935681390196483855056790655966703,44136910331282511389182649236364784,6204293317657507113396801587430188411688809953107017866741,6204248418865795911825323211079917295858822420565315689976,696973397761173752458366480077897699171834,784575263360630715631656667356364155450403730728933683976012568060421905919]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 401189704295898812928877556740706312328649724829214209193001360965308864324758228474988991894776979089731691391080008010451153032655147282585035073315156233449953142887382367625090958501214893016076080216961426425779848156884039967456919663010886015051722843784420802937055505704705220027703894641968888571757333624105003814836891451198773016136285694551209728780585207736776206051381131946941751274427885620976339251134594944090525995325228260617427710099681102191871306336968740616017029046669495630620945213738227232557346959401501140405780890890049427001383818233873512567376767940935133092995664821659249829391843547973884585243302176456726522840122711213546183624881130937856903086364851469730832277743542087310714976312209966927669186916858998846922201238965575972340544475161143051529364401187992195207156434401993035106273750189014075686030364100059559975499114140436623787253694413497435378505506874897002751577145532285583675117045933281790861931383982512894233474973359034871308789924974619674845354909960356609785429541329849259960759238369814264980522869793586946029767023675883655765962246650743685573991273210460073227999000375568750474133420821262529787251606857096660657521735567083923906015935232384899917455763421467386060397469411632659036406681564379989642059677491159871280428622318682097320966706798451149017304053617730410726042260314073040643674320914249111133925683340759426053307729702828447888213352131645155308287634815231284202306276285742107599372582845726469024811174269913175312779381849255678823458249665573994087358587656765412079202302612599467247120507879042513535363741215563186841820658818221046067757507248649059653597708134913569746570427819037224654882797297452107920499114846745664190640006236897740414491939882740783352648455306706126421864197691675691762135675844200074621857877651852153197874461142962502037411300972807348817272534249173022648742830143051416806432427834346285272768950086163088918369278926390359958434914576377928345657945150211794647458681016839159811503456805465156711193320684098721215754386129624178561654034471798912168033961177268192188118404946110439512391929640662029120300276813557604372347683318152162112402097875617062402940375960707177665118450740123700998495104004560385698436396379836096476631076342567624147901001742977380202801793511739067068478411078609607384402476388983625795481643029795957572890024755918723922018219889225323593624951182970824971023441019822130264455079051230219844802956356562243370257762342497637974261528905297100559611174542731192474648045128952564602681398946237257355564043275713461381724957396818281177852378175710458951493607647626582816292360666724728201135709855826406405248210670391404885784580637472816779729619068627284792481800470200616748641803432236984867340248562222855932714220257922662241302017801804152019907598031256872221140182679789087320275735213229668213613338289266676073280401801286276288228781754)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1948301961156591604643668353935718620548438616843815949912389285503341695079662556598688216318266678835,6364974126033951783027892901355242896684280540311335316424513713568839809211956,15960489665327437164239745481278140133650715110056379754736628802272129454776511868926261101316648376311539,2967432401262328468137103725624361966477044,5467038223854386411724591472373,8207183557138646914501287670,50423566601017342346357303510356838561927774684181117679017719,2472506591164683164654126553410762443638145026203384,20856398220869448843259789354326545165546689682166882041,3021868273832037004734225569171607451180794,3010979238090566973903397581733790868414203,2967423095124686850580085631982524537347836,2945645023641746788918429657106891371814653,8262797686615782008771682046,20856398220691042881671544369194259419293445196081110783,413067447188578426764016103913234512177277948861826114331336613632,21329316764854870626864299409630281992074070893795581697,2432104338483879684,212686864880023668839042299918879203077,15960489665327437173689372751450262643298745671524567124433700975930660384181457173172163868244183147978563,130748933836260497596458974881157215318162956027460694586959647837218472748371959304001187602157260924384288722,1071090330323864496123510742897709252402107663890951400864800519013669975951831864875980596375878943872198327246822,562238000368515542317383249151653936081279080108357518138509105276374178049314531879644939372037482323943,40242836246231619887554211526123497,130748331344104632745332705457544054071483033292814499929649805076490649510954879466007114174902753420686499823,8774371986416834352047198386103164405387864982515216735939793659950534701734797741013332694599924247808910965977751542,20652862925963896071164887465958323340527532904252809210,11097327934267900012011212907024529979356846077859469862210652708863]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 17458259243082830277310400883242434052299703707860798231474089448627532805979960210189113566881306052674509663127206922725387442377895068652024227069569895964907443596911052872066538273217301340094499615577840051343412154086681680835075131467022783994734940177508293151442787092020979284475385639625493683337587265526065973554290153770967964620603053447787392541634235526206652956188210223094802191616237433401199019087415607053124046499479943060199273113028823385290137300949225678228314523710371126681100412236639696541678402218194797199810975492730127946682931746834349353440702858659288632326800050345729957476524524964444360386059177971622433127191117070789189977460368325839981552757098854884710028355044965728302868165849656227104492819607766521193655993673244304069218155843755194648724891279672150983272233477672166516462276507927196903188791808228437693060644912258206365426678093607495371897832533180523858838753800740251161258837713955511890268975004669604747685114636471169816267002639904201988096101155418840314999117457983463192087361460376176549651295307042632502032504742701176737268531425077321290446780234256682048757714419500433026473826011983530736510094424233831102020655382365588962970726562849356834873792686146498508792680463096735104435453383539789830355764300076517875965733996503744672528387948361645056844565007290549878736818684415340414157568081670268711090474737689039775264141527009536305134650714059204002592794811569979826559463891342795718864002008412622181412118021394567629370968798929617514189812369038660120687917317025978228616091701313499712650585141585999242561294842560750182095596225952151076625353429196664577887057321535046282732611771584892162695132470282731738437785219704974392086447772995927358042151627676779652769417471167919721773942287676313302019055642708203962424377838138138916891846166698964925657939319961303978135233738687304976054862977170164961832315249307839612614934094453673872080485296473302059374166704504949456980153174325532299953096586551173189519469962555648952860923938862688371799462459981504525272700326730008112961067806675211117031513241910092651673863845997344450989954903845456492479991632284273494229289788009491845500327822683532062845693337906831736959519999429738872586362465152897197196254143550129715346842962483794300296396596292781857650683081785284044965423405093327172482370490553295786179763714199650898967030033737045189722551760991720675213105468102882928313895227369307226945712752656845646264760734344290631001741090120178667586985498903156022313929598387400007795228113544229738977924519644001295935221166298498092052602479065161082012063215479438258249051859862812498328549128954497644417045098428098445941038065780753995983862684461717722094561381840976080451173733099117502082579589273464048546493952593788364135629310111361489371972926866162846868560518081774900270388176996698555000)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [15960489665327437164239745481278140133650715110056379754732609449740237420633508750756003175768021885100407,196734181878692968323995854476166865272,372202663164069242732033835730715386233,1431542091363605197568693241142675294552543096204701401964716413,4605853699018879322664003577050349044377838194627778454094286867140794785378337021750474952980880012794241407,1037271317181203338882721729235059101710277546947042227842045028028141177225500590373151889105066720711501217374601,126620033829854377212475698035069042010255162898928670329692119652869962051873128134326002295422911240281891219,1037271372231894278185102172356312247350171321743626139388707249266985911010868635919984408269485868417284130840988,15456547098871517617363750658357847129650964716670637574781968675882334192503567369149613641641551015813536,220641991901282663348821636941987710601443527427134835680120349961638547505892481688939638737183137,40242836246231324685605844165337506,126620033835322504024433227846000297578049216312311594323772917325515919108897845456820748890651501466323362216,776974380606215445760062813445602296945799937574656597176111545348339638698,271466189200877704159996677438116647924277121580480953556810570218593311542500838073376690890998192654062251017488454326792855986,334986145461851587815856669872042451380,25962752021863400093072133259633078,24309140885626566414948165253271219629915742647,237829841470435504972405091666094936406330509974284205144918669263242705493168873729200098042290616,170160738001191720477221291090109505979,4393111670635510112535662694940618629565,25962752021863400093065536457974206,3005544026357473582090368649492814261756353,69691372300930018442830211555778,68633269364747487676801955947928432217553132182774408511062427196441321065860478755341737285711405507,29031961576633761373566239671594048534794653458333968583857033726431809289834106151461189689796,8589247504806682855256203717,2891189866961377399009338745018427251696070,237095587778195006392494290616947727089937859618716755741996664116391435002437725803066015359279559,69691377136633296910143003402696,69691375925493147428529279967689,38313243082525698025324901408893797280096714,8377999072798192303614307388435142597996367957637522764989769446002533686444697490636494176625099,237829829235783773068491353716281343965538218559035652128291461575073171403575395150905808737378764,69453621983529977247144821457721290880220218452927170067814012043716660670250763896408544903117775309,38313239094111395236626066630860337257161166,70273807589775007018493339361713996265110850687112547579577840668978878783010508489389481389746921935,38313243082525767351178093281168873294504401,1022712923448686396415557993007565106768810387398699592340426247175198198109299546701166649810,8478225339785099136152123628487852323867141207230800918712505606886449760302954763129066602209747,40242836246230733957379544970731989,570911791224741243513593725497483735,8664785607639999759484225263156453581109087385042215684578991961113348863826481213996312166777929391731894986221920732,11419293827322253826093745420911149172354458077,94845505442282198363197638170262513003131947435801136725808857485517280,8378031676316017607658870783586958804599591492726843091358396236420634992675480771959955302490595,8378084647209909908872873701202589308295284318160774092410758507561239464651638446121360912654823,40242836246230734317731287372571113,8378064268891638959436251078717973354650241873010294201656591181548472128132352353020629370380780,5871918700677753167547228294047845749641544614576742766943177381753515648159699332031466863543603607835353581,2432033963297251822,2480178403949199236173407357598317217921733908079088,4671318044238017069016877420350467963515992772530608647639309329323123033006567744909146170041407559894389519995847835438217798143]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 38468693651201901760931187412772899636812119580465348529700815463035440619034024332972509664104087830925511364300242485182345602379030336021845484363608255002968546981239150169481342350039448960002939892308375877553815272187766214338133295524210966338793223323110822277847247169467474518567523121296465125217295294873071353150968537877196584183199313113411342330138865662041391566620153930124807768262886410282185365770958070584603379627621812103880114916970756429428323302823896210299017702287199680446414974010137702567207598276106666549247917244895301410006339496993981337956405994920733285138065136204449293612091983781288537797021789667758114099260447413886000725537284277998789338710706681177476421510592361389164065037551442181214652887111269335350249007130630021295791107902290785322254295682845486693802680107633405313561917404404667964899574698671968869207703617685847667450529131267412465377547826123697382428186703470287718550476212107780155940736192309907833525851202274077851110176090803102893750476600201787053424422859710991171348066677203138344885084625522137770976859438743400978365103925768561569360933585829660109993647430277372891589056332925426407291934637118658883553100569754562032998258811518041210731194628233225908391063288528490919879823659182870657595253027801886179461390152636655712291100172806134276261236844126786669782289693334087116521148284593770699693973784644321706357799794374121871922178803093374613135064825567491880053940193584323443280255423052087164478512410331705766834439401118006250552978834851535928324718228067258834838301545460206345734258984296848318776718323610964996445198727925442872919510352721081200039408596004397586947415965834747461436316803592334474834823537261018220860750877417787853560470642748935618915541855233042228439813384304804482467549523955890109213782702825227744020496692815012638650488422055304763373153492394739203790887134349358736802566896070460243844225217599848292370874044473222738599412167053383103366966750519434403153497576444188546354052496433249849514874022564048945167139578534270819048725293300904082462153626668860272605432407690556124393279434286838602476990110587502008099450002479116145190325583427174839685537272816844497695696763742537427626488038493412696361455222574755508548638847551680975194563895632024306209898165503710458739832757349593798592907892759425394434724537188803326931315943077749903946714734687580002211419328251793459973381454693996738533612055116177755547533714710377430638169726632545700667301132050293580968841464011514692724949169778677658299319045447892238640446804644274828811014075841678608897022108030244024239204219360604716001223601800050633778489042492794328485299256189101267238326718151320790780145730302821571807622687465740403644865933719957744307999910162874125597617820776515177112797526429315808651084674667190297322092820205423553204724456699719281119163412994652912396819402367095605769704467922314081603268)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [298741643017032163937809161401654434070159008286,68633102490760306841480155013166333489140254321134437143890131206489489276685076178060574190309843557,1022708944862795118122420749949579932202089583749493213558686723463383052833323446434162385511,15456547098370895655819787357796513917267475939810628702354628182925996315670234620919776012729919276687976,32453885830527166613062892896101102,1948301961099540669462859555820085465533534559333054169278882989470243825741114482778335963564757590780,4362538615297403064661245015756722250493,81210061156642115520382342196805927533935303886835703234934555573547696799547210316664527828453270270,87771813330991151293499848878158791629994812179515340544211867392777555797145338086335067359522431743,93239940142948681104431104445952845043377735756748371635276293908802438295143777894393850302080066305,96520816230123198990989857786629277091407489903088190289914949818417367793942841779229120067614647042,100895317679689222839734862240864519822113828764874615162766491031237273792341593625676146421660754691,15106620885559468225639395378117336128232555205133067930444461458886027419891143096107906562422192994362117,5566400987311455616157939597100830525013864409757426983686,4722653366777495269352516043917138961162,285803329829580036330057194135986021133,4605853699018879322664003577050349044377905627405341779928348140631300197176955369320794252381925889619895055,4715995392475955543414165143990242404213818896806478639237337508641426079420872134465733311731840903888872208,15456547098604519237873636898058469416379770702345299509487387079638953991525789903427033572888680754946833,93418220294534164731987281603880649098098485227368535478924214862860078597561505420265245228881384529899609984896234681282549830012035506966,4626778406756814727425548806627634540879634668481233845085893012980434559424747542596456216294395541548832462157625819168547906406,35992595757030730907555117495721552150373224,4605853699018879322664003577050349044377838194627779238746971759717638496615643813279597231293966151072195437,255222242162052815528809434832272925551,127867697080233852201966502488672130646724926301065969628033523986882860677211608717971887557121289023284945777,1047492174452153019849677241861169993951036805612562303650086467837833286603598453843942110717168340682296535393140,234826097472986531160469754453541996419801134716671275072662928004341260970058270327011537099793269,4605882821716268155010529609150655978168524449102976351276645691448935372794795720376665472893405126843278203,4540655653619371555058409362281067553660,683416276525939834728083749275175823235668997309349887428946217997605848723836246883067722610251754793779978806862720,90989004138862774146880756368002474927861647123335,68632568404362791836986792302369383930632321783617430448682097159183425598576776957390027776959030225,94845505442282198363197638170262513003131917725240193876682259906536402,37731153502362659411263517303196459371543250665637003280895734203643799402238691023790563804345662134689091134424,15456547098370895655819787357796513917267475939810628702354628182925996315670234620919776012729919276688345,562238000368515542317383249151653936081279078501419473879518829734412085708151929357441945589244647023580,2532094848953179389108803450861857957246458538840183375616621158918665024855612668991342860788073086570581798936429831133,2532094848953179389108803450861857957246458538840183348650092272573348289079064555466933890963841961535640620063457911774,309093609491354905897070733747785395171682310005240266196535777596487643135702085997635225170021950217075972359955423,309093609491354905897070733747785395171682308017281159332191782530158907996757185920507514673172732473909789614777312,2532094848953179389108803450861857957246421479038143126546831732207778156390520464421880029821620564684508163485689029601,309093609491354905897070733747785395171686833354622425171137824236399597242588406956572004137744656085859036137890786,309093609491354905897070733747785395171686833354622425168727392638105817432536313395558179546112653420033438740751331,4605853699018879322664003577050349044377838194627778454100274639393540985695892762685642937509610621574947812,4605853699018879322664003577050349044377905627405341779832566073200954145352613455906525872693309483362919397,4605853699018879322664003577050349044377905627405341779832565342271713181435983745883082434576150561414030310,2532094848953179389108803450861857957246436306757945383185575386520355606930400092057148782164512319896358226901160010727,4605853699018879322664003577050349044377838196274087314130163873789581163769640058357298191024618173813072872,4605853699018879322664003577050349044377838224247664788590666590424057267244598643063807906795475850739426281,37731153502362659411263517303196459371543802899734182358095375076600785055912329394623078813916160836875619247082,129115360329519701829065800980088968169635879020526684186399413982768891198082116928000929076435318213294793707,309093609491354905897070733747785395171682308569474798482682528099682542122108131626980437870835437429353811617620972,37731153502362659411263517303196459371543250665637003280258141222086339426607711141336077106316726484897955423213,15913070617227907441461874176626771553704013592904364663110446219538251385962488377411386186580967326589934,122913740066140280969867482253487123478478213755392791766820412747504536300260439956132237691256361372247761903,8304979414635307720118859685666370786900951240690310802755313177232769064470867525704923522382446102744319369012159472,4393111346057514779892261002879344681969,7991968493083681950412153842,7989550346296547512709915635,536331906915403009957790623125840884,304807674382112292368054210234520466316245181429,562238000368515542317383249151653936081279080108357518138509105276374178049314531879644939372037482324982,83424838409510625056552093953333213231311094914103129393483598880968782665760161974803892723548932830097882326008,83124224958915574403382240436944178091807007547842864450033065636612659910545492094040539251755682436109794649082,81921771156535371790702826371388037533790658082801804676230932659188168889686812570987125364582680860157443941372,81320544255345270484363119338609967254782483350281274789329866170475923379257472809460418420996180072181268587518,666178349790275187553960941556391269877029521028084422412702401631918207373030881480323131165854213030022986191709183]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 107983781151024762596263729206068416648319777955489510393640374256898240076347695433331453817474754306506846995159904039515052800388574546131788698540279403864650026401919853921919219478501383349044224510055746810238522157276649555051992034330681927768633605807626303037171591496583234330217427361856808974124226443450388640703030645986522426581210920613041599252047951754078813329441842957222059858859311222738295286066858236603803755289546225221863882339701410041811784378637520325879769030460087107403600942902817787227866916756937967265300627417214694916844564653346815444130308577902889616232838858309046422041862432714826294519629136235393665391495466029038343698321979638563798850608217929197252278086282555243108605177174974336217964907363744423562598198667186304595564677253998717180945024110741267007291519397726336606130376632573140964497022029309461064857876758619666251371062453480077439657964600613558421998172665240266564470831602676993343772260587123740920926531238281332898589992321821865697797967877615138719722095746484961975635772779257825964987192672239644389990540847451199815622480978358177273083032438182008285738973360738210047720942122276672753985855168519081925784049003948916666293173960294402369389974319477691791867752079718053259022999421354034446455703544807639052324089884358962059877231225888729936942204543099861184034865281262245502860031777779623960234384551689668946183922773225820253944089510445466918751110222763955191505411095711530952282809990613559118465111965806028293581237969478199182367720965715155292718293434527738344065000861375849667542524402930003397972360581484184719753460821891263963006952460032318955011672387515019831632264998568246582130408928605631138761214651510554869540819368089496124927796004249511581652373446057309787150655630692068126669738019086578178335086039611865441122156047852974279722676747324852828593688433900670980176644182745845256019155031736256347914736787926915483678434557364333933793147546778667297248912856775183600972838767621660532174041106048694595658178282268228009775046873032254616491901843182076952821043481068868809845017733358817781431529600678426619029132632499571157469641477964951283636379315664336199722117210705050677271558128214419195159542722597043454571464294429189769211725673244621986755453619673307349206642277510265356829989721081363106294106137235829965830301339024311194188389650787291236856902876325218180809785990228288897587443077762508058149914705190061047297384073762130793565148452312667148805908998675716896738485352872360368997999416607142304663332295603180727171695494765738782041301341775985403891069500392625136700270886327082984213503625801301175723300060399971708728980062164413962097083586808967740524593714582227565634504320227510816032945476702865044040934735764471814308447996541942457430309909510826848924231391322404773075830700045865150135951247765276131646600032662292802609296820293593251996707502056745660867503647094550426386053494127450799252018681009845623007556937829886566369760946743635293897862186624)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [81320599339633201338681213812232213597980528183510196592060171154389687313131729474294706772030762880829055149056,82973973317905979931115408152371906865253008697941653781038103998348362466812413818493150866893640047763537372162,4045161442007580173031054792092164314274288597823110928304721798595039762589433232912583520567111775757838360259275629571,84326678745610727093466575350762137630284365145581248445186570423171763679786076775668873359430943093707117798404,123753841448556755709193340660965670044283167068089840372293723376706902600047642186559411623316965227675886597,306770205293797436024694338410654321810381841414,129115362570084663028663641009170937073249265154179820898449221881764764085739920431401796517595329640202871816,15761152383273612589500133118307548592897888660802495946126510419770795492039450980724796505908898177328137,37731153502362659411263517303196459371543250490390765113702374390433791673202553512693668010783352148966611461131,37731153502362659411263517303196459371543471615909533799661170582514945106028941489912357653165022020101258454030,1392033864527867559864776884114383736341855549574181290456707837095279095930237828002579031148577248691803261956545131342445125149712,4605853699018879322664003577050349044377838194627778454094286867051559136147437515620373541930388478809449490,294816711862090774334213845187049452009687196691,562238000368515542317383249151653936081287308032878635233467449007777487724831194398720983625015079576596,123753541322761303883429125963700073872749898767593210929256046778167362560906671504554665357066680912283018262,309093609491354905897070733747785395171682308017308130795180804143112878571547230022446847089529706303218590710604827,8497326630183288091520713353376417064272124201723537636543074585705728552006318474072594496923552435961982881252877342,294817076648111426889299569226951935086718723103,4605853699018879322664003577050349044377838196274087314130163873789581163769802357251835438979022436119454752,4045161443811389366288392283275792618725831710687653169315850545622245641634240935557495492252095604378419041361155171363,4605853699018879322664003577050349044377905627405341779832565342271713181435983745881873508756535932239324196,121299117040483270621615911127870613593125452950462538229096211037964641168170472808725599386565793715119563813,123753438294503163704435440321355168629270315329209358382000525990440349887155532993847202086285673195089536039,1037271317163285380945299295550599563465729992722069063864167831748941264417790255403710601542019700765328360449071,2967419107278430314271948121839390065534000,10750244246116578343970461430548399188575757365,570245987636663201479432173883473048512910362823092687418571823009022252031937179710735308981758471644778328988022213764555832,1037271317181205526333784928436820457463980329753622096981849095222659704563061011001111688122752570654536507696191,2464468332159363198604006286830822887030037397218370,7988604249686495094542279748,37731392075504864247345356717475884744365398168799907668140852755517197187717429028132542026932865938691325011015,581550966646878238238087840735500354509675535909236704574327730956352052032313019996188400460287424915413703662549914727064649,129111906643947482676766750875732019963728123455177386476550789837921400783712607565198334388118653977325839434,368879349547960068857082329375143502924,265865153430275555696502343445772346447,3383846878850679839571478500325246038007680086443746458206848151561296,8094989721812582461916423250,70296009876373811516281290467956364004940951649561757418704637859669239229665430365118845419279454017496459428404595369043,334986145461851587815856636886693618772,2432104338483881045,1047492174452153019849677241861169993951036805653000577744520595259044085379454819418602193984562817378390393332822,2967419107278430314271948193896984103461975,1392039959051224063813496851978907720716275054624207846506300790054501274191759562598671001879153858488120123340451185450080895346007,126620047274611643449857747563543802086414252875531926570853387440563256199043207417611192698662975679081063829,37731153502362659411263517303196459371543802899721016714698761160869412316605035189507548408059189017948574557592,126620047274611877073439801413084064041913365170294461241660520199459969156719062972893699956223134440559322533,15004118660684602787341033557383643672199198311903900303437589281244268033547397392460096319247816117560748,15608849740805521903182227043228894381985616766990539777753311160905257644799200036438896836366428893455791,11419293827322253796378348774783564058076652992,2967432401262328450003216431404924345886145,570248489197389462400556266140700945525130648391482078320987765215431999976446874714045513638474898810204869766078954351994307,2532094848953179389108803450861857957246458538840183294728552629706242034665594488822189833485520637144613064080447612357,126620033835595910365031104336546860356438918982980740330995068303089588298564222540886042315755658928887801336,126634276372958231780621095437264812984304260969394519991425531191532635749632261173405895099677392439030687230,4671980257054725605959117842077097586009651906818306514688636616891288562933351421498204086029671846234613550670000772818556528127]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 6136165108139588128331825173904520307276051436406698861407176866410276032614740031703444879201393121871181088118448303201003094503053111858002087213251863177757918435513777469739831401454961096367755438277929000476711613885355778778205633350190844468492133118624201630736502190871386172268694915912875637838134059270434243548827451447356418820655427197537968629077604727029634212711323840762992746404200845809897824247858252730668256985385198976305271619649907083669638291975670614471476635221070591409700273624879604826921456897563883026103289974541189259511335703887869445750125711709923406948884736257859732623020092447884699952957788656896374101279510604370166949343170136406757997055773622438914028163957583483715950689831732476781971945669197188912909618431782417390454706572030237832590209606004463946582900146818065891916129197786535414345491178149797360462795657999722560830518221715240200898612659032188909433419017297080496688010641495485672183741500622707361437211522121842771205243314982108933006726592340701590505604819295285876869575337346183401119921141149992505679348368262634036127037930294262426552402015132415090025970765553159843893241247687350921957263166069507979390050429082135394931528848247575918796065649161196037655084355877496218356617336745146026024510173377716111867919339829931877170714573844280854044333007647967446580180463837848996636150828459226076459382218096831696750091129315408308031160647558497118424873676836812107408346459577825650078025755434840978466743813347329347227882174247343139158092410900109049684884049522095549844895421507332921325571897517145672267312331053096369691615212609504853961015427608514462817742300564648115243512912801958063798073875709268713790897515820936197687232218804037058136459687670685984722185932500542523981999955537121124495305603837963553471786116280506984158868182206501187876704203168494923991370041783596638367698926452438495627183937414990633877931561542633369816448841077364873351423061286932609139227326149165041518049048938172391595769616514761939867457359429635669991223026740202385678252520307120202185419848160594542526479689114956631485574133838095018103721707936661476286121999781516995581910491912042677619393069229758435601077183258001139641149322974706342351652291076095976191923205082666980475220593250215908410147040159791290774415794054930198477925577058426135817222888769057792120751275358469148691099876788143238352746959741457127696045837983051740060095728747228363650168711475898299430027251875900452288237041194652699441564779324662657062372051221876731152507968129728235475501758779190982919951934650280282384235839084712482486981227097661121730756224535133155313710078480302443339847978598942779398287398286166055723466276987619760308572429639507084251465893202049650074952855695942685330441197560810538767515260159497072615878803087500346618074749612737039658154355575907476441358436819261672951545635714562038277996152072779051611171038083654517418528320216624339606605534701580281881428184449302343486504727893562152947774246218106410443123308279535778635657645470388451617350372239635005186017684)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [309093609491354905897070733747785395171686833354622416942008075054196697938017496912159751399440626656113713131661130,543408041497346888672748023161399214,1013673161260209821401476118739319806174535492825033711381429819225570012577934091564847972037272828581240115406767,562238000368592953663980499179252972747638623883581328416396905165108293542322511922149559077707402291120,15156421302885605452649623702554068637805044376549140571703878960932800915727324877452735373683001590392753,562238000602236906077593384302071156316817480199862650237476966152565039556982392740553601662498512152498,8378031676316017607658870783586958804599665049515995546676581003301282458031556139633330436024244,11577820488559838667382524190705873169327626675296731456568574453686,35737916336516325905704919169079069139642324,4605853699018879322664003577050349044377905627407350550569377189327063187839588706215754964786396182408701911,562238000368515542317383249151653936081279078501419473879518829734412085708151929357441945589244647024601,562238000368515542317383256565063401689954570353401896983849630620652424092802152500416416231345770047476,1392033864527867559864776884114383736341879996492938571144262571781146172727973650077992463815785107338029128542290404631077139359734,37731153502362659411263517303196459371543250625197083279826435641170469183464597961152643159944585759804901926904,129115360323777434333185090505175438073019503914234779263590213180534118366014965469120306458896867971368593401,170160737971481163371294964811882014716,109478809473705270608764528056358590273448694643915994378119167]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 503316710255188217393109457044692556142504429330111759436960627033830718930958065601158267887642056328237101713476461013065274513112403232706067045261513392925201347482974368079674816884030373290427228447148488116800649994558100120128022007521172502796116403520807563901252263979770165041914630919975155967731672154984186056644745990637919785194505466818585786367404577175288266188888857897856594119650192587934441270721109720133320529188710602216107174255421707057779010861317625408352099799630676331485335481797352867957673908809860485572643223718553695809064251303903102928921875126455726743931109232689516639962132986969712287685917978215465963655555752157011710831994179290191423905797906429817976721009647206417508976919311588195626273889220803483524264310062768775741922843449540865567930396901906546933112337315974679347712695985889876655678038286139597986050667395102022569554785312394514711370830378095119281476728683442307186272017394855495081285364029423951244000622958937227233604867323215167162042619965912961975563124062757607953470137306318433809471500475778734842235671673332274241826880795316408855545073862362815419374167323034923033353162599390456957112768792838628098573194042372307874819248629440381362921371069306216519772604822641310342290304946848796488412597425287965554139635110340456099720066960571520427444065922357927364951607173964604754558269820798108095746959501464433699636284247895827482192388458329650753063314927457705078687398853973135069984146898872207189875143604425327445318264632102216476495581860891867416071882031486573046774141515315040709554173788816367881201614418825858163039001960948123728823325974095311515907718270785252318984740723297942530868714269099844668191531842972068612807385845130762455609273378311136076987435724141386739583433130374340009696330047669334454678485726473937172172203851061576284635631460685215253802807353425502150907725264069653280307074914355090259586681812710888455299613015014046105806514776270734288211955273198158712217131320563167153955738824602151818372643273418047779163205361478278836584875088958372091850260607073859792427178394213517736386098364412082743347525972572547860818527508009614189119018336492141048815607047535947483439586318337592290565138763190675483203272338603559778551350505832728097809765449776383670941223862715696293172184894406910183383740636613737643433592986809744748442166080345099853815827124593283757775710742591135065893185002770984692195940970522873745132416148282558514822860716661080700577801802913583630531906233301543095933547388098281190160248573007643764649679377089930124575135038263853042457562512315470813319892875293519691322700687123859158356694887945033974680859784972214761902831248380907133946915423759413307206408325799766617354496421064197626871249115567326964087234101492236394383794680452711019688442011024403861142638543130377)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [8377999072797828053197015064234345198888764925191532627821810578191704270379166991601131472398691]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 356 s12 10240 (Replay.Compact.unpack 356 10240 20334001974305260274971364105320953159735837620121607181492005865903297998273921752694139737761628552844333202670036241806562147981593180067080473111979089501783846826536404387319360845119467597673635386685549200939240966225016660919626132122544404986382277243856669344446995617016666949099682929473353927504920174269815799896418949097637479995239650496732372718292864559972638963013459294649235198839341928768447800641272402823720862660209816778419520159229560133199197996540415757759567522686300552818512233215473284295083081766190086861834624546917986058356486576044250784702001490632808648732078774514208050886462807267565608344459061630236218925691731968998694371567289341463575127144696782121489741995043682092656622690627808563664362687986617174041810344920291091387209095022847690274781229066426986363328115831117634916096665792645608381356692892646042537618860957761361825190011342104709789451072379189268517597091639280271469250040350073893328176253898325561905507813159131897284770405729527610699429259615643437611674282536501067246151302218622708446758445951773002998852349230373360797744550253494659175520770370700047158967939794896456195037762183430916685384331452646909484661121707675213769047519407738802606059225549124589642927616504515250689206305656845620438428124022580673983566598940603452524142286508489175979797743005651901747690941363883646850028833876179282194372328552066867746765106783183651266358192304478781478369057812309323008225535897954724111536336635848928943115332837980409432825192852931242594497162149425665225020098814480021776505401967866691253800933563814710557869949998025506360620966685610976568357449977181708214984552393750293859709194113420878030048401572275085377892221331471272311547663295341186187572351915542009866642828137538110291014894695202547949047037075638653918961590670922002360003408938927011587210406037636615645184082007418442695992371937581410574752585691479559663699788942674817506486043976488782144509403551459995681)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345755866212204890666336324391285967000113910270671969667979936328 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))) 10595
  rw [show get s13 10595 = 3618503004345755866212204890666336324391285967000113910270671969667979936328 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345755866212204890666336324391285967000113910270671969667979936328)
    (b1 : f 1 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b28 : f 28 = false)
    (b30 : f 30 = false)
    (b32 : f 32 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345755866212204890666336324391285967000113910270671969667979936328 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345755866212204890666336324391285967000113910270671969667979936328 : Nat).testBit z.val → z.val=3 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=53 ∨ z.val=56 ∨ z.val=60 ∨ z.val=65 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=152 ∨ z.val=155 ∨ z.val=158 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b20,b22,b26,b28,b30,b32,b49,b51,b61,b65,b67,b76,b77,b79,b86,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have b28 : plus l z d 28 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 28 = true ↔ (∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 27 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
  have b30 : plus l z d 30 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 30 = true ↔ (∃ i,(z i).2.val=29 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 29 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j8.mpr trivial)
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b20 b22 b26 b28 b30 b32 b49 b51 b61 b65 b67 b76 b77 b79 b86 b90 b102 b113 b125
