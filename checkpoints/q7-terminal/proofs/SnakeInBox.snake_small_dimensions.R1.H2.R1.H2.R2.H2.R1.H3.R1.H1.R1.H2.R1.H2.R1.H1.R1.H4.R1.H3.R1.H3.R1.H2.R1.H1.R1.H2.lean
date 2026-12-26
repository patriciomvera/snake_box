import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (leaf 841863304062557165278745624596)) (.fork (leaf 4588025) (.fork (leaf 4211067) (leaf 46734412128261)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4243765) (leaf 138003676356763))) (.fork (leaf 70926889590849) (.fork (leaf 85214231748627) (leaf 16084282273381965851))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 56007327) (leaf 871577492225609516479488327712))) (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231)))) (.fork (.fork (leaf 57842559) (.fork (leaf 62129454243881) (leaf 52615184480))) (.fork (leaf 55597677) (.fork (leaf 42548682827) (leaf 68727329300533))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 28 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 16 5 (by decide)),⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 16404059292234702979) (leaf 139104396091565))) (.fork (leaf 86322065858587) (.fork (leaf 462973264647) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 54516201) (.fork (leaf 132505178595529) (leaf 138005018271867))) (.fork (leaf 65427854876711) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 10 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel)),⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 41206341687) (leaf 434381398715))) (.fork (leaf 21441080778755) (.fork (leaf 87421576536091) (leaf 1010224360840220446634527490072)))) (.fork (.fork (leaf 56318661) (.fork (leaf 4391265) (leaf 689))) (.fork (leaf 124806583574659) (.fork (leaf 475457037097) (leaf 4588029))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 20 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 4407735))) (.fork (leaf 43219853397) (.fork (leaf 440421933773) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 38118957065) (.fork (leaf 4473219) (leaf 4538825))) (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 46732801187861))))) :=
  ⟨⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),⟨(incC true 6 13 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (leaf 137997098901563) (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 85222285795459) (leaf 452503003883))) (.fork (leaf 601) (.fork (leaf 52828443) (leaf 911196409186092210184163819568))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 1 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 467537224469) (.fork (leaf 85218258280467) (leaf 67627146567755))) (.fork (leaf 460020114175) (.fork (leaf 673) (leaf 54139323)))) (.fork (.fork (leaf 44535523155985) (.fork (leaf 89618989211651) (leaf 4506029))) (.fork (leaf 455724622579) (.fork (leaf 25840603766799) (leaf 42817151055))))) :=
  ⟨⟨⟨(incC true 24 49 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 19 38 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 16 32 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 88520954880137) (.fork (leaf 53598585) (leaf 4506097))) (.fork (leaf 470893077275) (.fork (leaf 132503030833321) (leaf 67626072629275)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 107213323526147) (leaf 4243787))) (.fork (leaf 102815008776219) (.fork (leaf 4227393) (leaf 4563499))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),⟨(monoC true 5 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 26 52 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54696447) (.fork (leaf 72020360486915) (leaf 51809779796))) (.fork (leaf 55450203) (.fork (leaf 42334217805837) (leaf 105015642841239)))) (.fork (.fork (leaf 42145980485) (.fork (leaf 435992208065) (leaf 822053845287203943693542834244))) (.fork (leaf 57285435) (.fork (leaf 16079800114231795843) (leaf 56367819))))) :=
  ⟨⟨⟨(monoC true 11 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),⟨(incC true 3 7 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 25 9 (by decide)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) true) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801751244899) (.fork (leaf 54352341) (leaf 62127843418129))) (.fork (leaf 476933612333) (.fork (leaf 70927023808577) (leaf 15976165094388424707)))) (.fork (.fork (leaf 70925010280529) (.fork (leaf 43756789853) (leaf 94018647187587))) (.fork (leaf 53926305) (.fork (leaf 139104664330421) (leaf 4571523))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),⟨(monoC true 9 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 30 61 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)) (by decide +kernel)),⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 7 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52228882915343) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (leaf 137996964618299) (.fork (leaf 4424185) (leaf 4571561)))) (.fork (.fork (leaf 139105067229307) (.fork (leaf 49796268086) (leaf 55220799))) (.fork (leaf 134702591025205) (.fork (leaf 747749031476021552104815771662) (leaf 70926889525313))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85216110829595) (.fork (leaf 15940131898786537499) (leaf 136901614280873))) (.fork (leaf 4424097) (.fork (leaf 66527500754985) (leaf 55614063)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 53332690051161) (leaf 53565813))) (.fork (leaf 52232238784587) (.fork (leaf 4424177) (leaf 88521357598865))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57465681) (.fork (leaf 22541129293831) (leaf 132503030849709))) (.fork (leaf 67626206978075) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524)))) (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 16480603444543774819) (leaf 120407060602907))) (.fork (leaf 56548065) (.fork (leaf 792339658304644129070137147440) (leaf 54663675))))) :=
  ⟨⟨⟨(monoC true 26 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 21 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (.fork (leaf 4276601) (leaf 1252872095844639916863203786938))) (.fork (leaf 4243837) (.fork (leaf 51407077454) (leaf 42334217707533)))) (.fork (.fork (leaf 53205321) (.fork (leaf 822053845287203943693542834188) (leaf 141304224751841))) (.fork (leaf 16516610251866202171) (.fork (leaf 461496689413) (leaf 42686259806))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 3 2 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel)),⟨(incC true 20 41 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489679) (.fork (leaf 44535388905489) (leaf 100617059377319))) (.fork (leaf 58203051) (.fork (leaf 4391295) (leaf 457201197817)))) (.fork (.fork (leaf 647) (.fork (leaf 136905641205941) (leaf 57662313))) (.fork (leaf 4530727) (.fork (leaf 140203907735727) (leaf 464852542219))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 30 10 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99515801968661) (.fork (leaf 48051224604) (leaf 54430859288579))) (.fork (leaf 137997233119323) (.fork (leaf 4243795) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 50601672770))) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 53332689936415) (leaf 4972718))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53008689) (leaf 911196409186092210184164016208)) (.fork (leaf 57105189) (.fork (leaf 141304358969569) (leaf 35737416622125)))) (.fork (.fork (leaf 4407767) (.fork (leaf 85218258542619) (leaf 15940171481205268579))) (.fork (leaf 56187573) (.fork (leaf 138001260109979) (leaf 45636067449))))) :=
  ⟨⟨⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩,⟨(monoC true 19 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 443643552467) (.fork (leaf 1143928535577249675705230868558) (leaf 58022805))) (.fork (leaf 4235779) (.fork (leaf 53332690018391) (leaf 4489725)))) (.fork (.fork (leaf 53823291506) (.fork (leaf 25840603750407) (leaf 641))) (.fork (leaf 69827109511271) (.fork (leaf 4588017) (leaf 88521223381137))))) :=
  ⟨⟨⟨(incC true 8 16 5 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57613155) (.fork (leaf 136904298930329) (leaf 4432411))) (.fork (leaf 16228415060087103611) (.fork (leaf 120406926319643) (leaf 464449839883)))) (.fork (.fork (leaf 4325697) (.fork (leaf 129207986053219) (leaf 137997098901619))) (.fork (leaf 72020360519683) (.fork (leaf 52212482138) (leaf 437334549187))))) :=
  ⟨⟨⟨(monoC true 27 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 16516663028424859803))) (.fork (leaf 4260169) (.fork (leaf 124801482776611) (leaf 58399683)))) (.fork (.fork (leaf 53332287348809) (.fork (leaf 70927023611969) (leaf 85214097530891))) (.fork (leaf 16079734143533146123) (.fork (leaf 132506789388457) (leaf 458543538941))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(incC true 18 37 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53959077) (.fork (leaf 1030033819615609698666218127392) (leaf 473577759523))) (.fork (leaf 583) (.fork (leaf 4210975) (leaf 56908557)))) (.fork (.fork (leaf 48856629288) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 4424105))))) :=
  ⟨⟨⟨(monoC true 7 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩⟩,⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4243835))) (.fork (leaf 4432411) (.fork (leaf 85214231748619) (leaf 16079778123998781467)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248))) (.fork (leaf 665) (.fork (leaf 56628003266567) (leaf 473846227747))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 3, 51] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424149) (leaf 66527500755017))) (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 635)))) (.fork (.fork (leaf 437603017411) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352))) (.fork (leaf 57449295) (.fork (leaf 4243763) (leaf 80823433846787))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 4 8 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 26 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 69826572574767) (leaf 16516663028425121947))) (.fork (leaf 86322065793051) (.fork (leaf 56531679) (leaf 4309265)))) (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 54532587) (leaf 138004481663099))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 55401045) (leaf 615))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),⟨(monoC true 15 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4309361) (.fork (leaf 822053845287203943693542785036) (leaf 122606352326811))) (.fork (leaf 35737416605737) (.fork (leaf 102814739554331) (leaf 68726792233005)))) (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (leaf 5014110) (.fork (leaf 54303183) (leaf 4407759))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 29, 77, 93] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750395977) (.fork (leaf 99517413531813) (leaf 58186665))) (.fork (leaf 54494462076) (.fork (leaf 457066963705) (leaf 645)))) (.fork (.fork (leaf 53778831) (.fork (leaf 29140078370853) (leaf 66528440279095))) (.fork (leaf 138005018599603) (.fork (leaf 57645927) (leaf 68725718556749))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 6 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 569) (.fork (leaf 4587977) (leaf 1015176725534081272640691126410))) (.fork (leaf 464718308107) (.fork (leaf 46732801122309) (leaf 54876693)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 137997233119347) (leaf 48934106603603))) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 58384717) (leaf 140204578857083))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 22 44 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 98416693764227) (leaf 55253571))) (.fork (leaf 57088803) (.fork (leaf 66526426865737) (leaf 85216110796811)))) (.fork (.fork (leaf 16408510665058967587) (.fork (leaf 56171187) (leaf 45501833335))) (.fork (leaf 443509318355) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩,⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),⟨(monoC true 19 7 (by decide)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 8 16 4 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107211175518211) (.fork (leaf 4440573) (leaf 639))) (.fork (leaf 114912455172233) (.fork (leaf 4530727) (leaf 53332555767885)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 955748349207967563039883952259) (leaf 16480616639220310139))) (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 46843117578))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4260161) (.fork (leaf 4276521) (leaf 4391289))) (.fork (leaf 72022507970563) (.fork (leaf 130304007577645) (leaf 1158785629363639204299945443412)))) (.fork (.fork (leaf 51944013910) (.fork (leaf 629) (leaf 4210999))) (.fork (leaf 67627683438675) (.fork (leaf 16228362279233740827) (leaf 124802288115811))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 445254361817) (.fork (leaf 58383297) (leaf 66526426882133))) (.fork (leaf 85214231765019) (.fork (leaf 15971660945005240323) (leaf 136905372803301)))) (.fork (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653))) (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 99513654485013))))) :=
  ⟨⟨⟨(incC true 9 19 6 (by decide +kernel)),⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 18 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 4571547) (leaf 56892171))) (.fork (leaf 42336097181701) (.fork (leaf 129207851311203) (leaf 55056939)))) (.fork (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))) (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4596271))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452368769771) (leaf 911196409186092209084383756336)) (.fork (leaf 96218475782191) (.fork (leaf 53332287332425) (leaf 4210991)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 85218258313243) (leaf 15935627749403353115))) (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 136901614280857))))) :=
  ⟨⟨⟨(incC true 14 28 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54122937) (.fork (leaf 140204444672231) (leaf 473980461859))) (.fork (leaf 4440493) (.fork (leaf 57731273269289) (leaf 455590388467)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 5218380) (leaf 53582199))) (.fork (leaf 4456945) (.fork (leaf 470758843163) (leaf 40133315338247))))) :=
  ⟨⟨⟨(monoC true 8 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)) (by decide +kernel)),⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 89620063739907) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503))) (.fork (leaf 16476099295160590435) (.fork (leaf 87421577486363) (leaf 14844816416771)))) (.fork (.fork (leaf 125909315919971) (.fork (leaf 46440415236) (leaf 792339655980340863884071403552))) (.fork (leaf 54680061) (.fork (leaf 4301323) (leaf 58384669))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 11 4 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72018749874179) (.fork (leaf 4407803) (leaf 4268551))) (.fork (leaf 1119161876109595754168954421316) (.fork (leaf 55433817) (leaf 41877512257)))) (.fork (.fork (leaf 435857973953) (.fork (leaf 4391281) (leaf 57269049))) (.fork (leaf 851768033450220264447797690392) (.fork (leaf 35737416605713) (leaf 4243739))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 3 7 2 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16512106102483017787) (.fork (leaf 812149115899509319876720771140) (leaf 123709622067353))) (.fork (leaf 56351433) (.fork (leaf 54335955) (leaf 62128917192781)))) (.fork (.fork (leaf 476799378221) (.fork (leaf 15976151900248694787) (leaf 55827081))) (.fork (leaf 43488321625) (.fork (leaf 440690401997) (leaf 136905641074869))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 20 7 (by decide)),⟨(monoC true 9 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 30 61 10 (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) false) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),⟨(incC true 6 13 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123705863905425) (.fork (leaf 472369652513) (leaf 4522419))) (.fork (leaf 68725718491165) (.fork (leaf 38655893521) (leaf 52228882915351)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 4489627) (leaf 4276501))) (.fork (leaf 48185458718) (.fork (leaf 54431396159491) (leaf 55024167))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel)),⟨(incC true 27 55 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119291) (.fork (leaf 140204578398331) (leaf 117110136316053))) (.fork (leaf 452771472107) (.fork (leaf 69825498701855) (leaf 88521357615255)))) (.fork (.fork (leaf 467805692693) (.fork (leaf 8246941245443) (leaf 66526963769417))) (.fork (leaf 26941189365777) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 14 28 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 4342113) (leaf 681))) (.fork (leaf 124805778268291) (.fork (leaf 475322802985) (leaf 4522493)))) (.fork (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 43085619283))) (.fork (leaf 53746059) (.fork (leaf 40133315338245) (leaf 68725987057741))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),⟨(incC true 29 59 10 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 6 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 4473289))) (.fork (leaf 16223910910703919227) (.fork (leaf 102814740209691) (leaf 56711925)))) (.fork (.fork (leaf 47245819920) (.fork (leaf 4358465) (leaf 133606032564323))) (.fork (leaf 137997098901611) (.fork (leaf 72022508003331) (leaf 1158778375661147563935220793428))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩⟩,⟨⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440517) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (leaf 110512261177481) (.fork (leaf 53401953) (leaf 4243789)))) (.fork (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 757673105447744466510940487698) (leaf 16512158879041675419))) (.fork (leaf 56498907) (.fork (leaf 124802288148579) (leaf 133))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),⟨(monoC true 4 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨(monoC true 21 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54483429) (.fork (leaf 62128917192721) (leaf 478410187567))) (.fork (leaf 66526963769431) (.fork (leaf 85216110813211) (leaf 16084264681195659291)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 871577492225609515379708264480))) (.fork (leaf 44025258081) (.fork (leaf 35738221977645) (leaf 442032743119))))) :=
  ⟨⟨⟨(monoC true 10 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57826173) (.fork (leaf 134702322065461) (leaf 91818415939715))) (.fork (leaf 121506840682651) (.fork (leaf 466194883345) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 95110776053773) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 1228113899115955198964373520496))))) :=
  ⟨⟨⟨(monoC true 28 9 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel)),⟨(incC true 23 47 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 470624609051) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))) (.fork (leaf 16512158879041937563) (.fork (leaf 817101480593356630685620125706) (leaf 102814874558491)))) (.fork (.fork (leaf 463107498759) (.fork (leaf 4342033) (leaf 792339658304644129070137147424))) (.fork (leaf 4260217) (.fork (leaf 58384657) (leaf 72020360470531))))) :=
  ⟨⟨⟨(incC true 26 52 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 21 42 7 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004481400955) (.fork (leaf 51272843340) (leaf 4440549))) (.fork (leaf 55417431) (.fork (leaf 24740957921293) (leaf 69825364353055)))) (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 53188935) (leaf 4334095))) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 57252663) (leaf 141304224751857))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120406925860891) (.fork (leaf 16512123694669062235) (leaf 56335047))) (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (leaf 54628696190) (.fork (leaf 55810695) (leaf 43354087511))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),⟨(monoC true 17 7 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 440556167885) (.fork (leaf 139104933028021) (leaf 472235418401))) (.fork (leaf 51132995575837) (.fork (leaf 4407707) (leaf 683387635040034771392100712452)))) (.fork (.fork (leaf 54893079) (.fork (leaf 137997233119339) (leaf 4243797))) (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 65428391780451))))) :=
  ⟨⟨⟨(incC true 6 13 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 12 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 69825498701903) (.fork (leaf 4972590) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 467671458581) (.fork (leaf 141304358969585) (leaf 26941189365801))) (.fork (leaf 70926084087873) (.fork (leaf 16404006515675783203) (leaf 48933703852041))))) :=
  ⟨⟨⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 460154348287) (.fork (leaf 679) (leaf 54155709))) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 4465183) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 43433863553039))) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 70925010329689) (leaf 42951385169))))) :=
  ⟨⟨⟨(incC true 19 38 7 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555249) (.fork (leaf 4424137) (leaf 16476112489837125755))) (.fork (leaf 102814740275227) (.fork (leaf 56695539) (leaf 4292929)))) (.fork (.fork (leaf 54712833) (.fork (leaf 137997233135739) (leaf 72019286777859))) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 4391293) (leaf 100617327796375))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),⟨(monoC true 22 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 11 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53385567) (.fork (leaf 67627683438643) (leaf 53332555735117))) (.fork (leaf 16223858129850556443) (.fork (leaf 4522393) (leaf 124801482776643)))) (.fork (.fork (leaf 931005867666333557035696324664) (.fork (leaf 478275953455) (leaf 70927023743041))) (.fork (leaf 85214097530899) (.fork (leaf 16084238292916330507) (leaf 132506789388489))))) :=
  ⟨⟨⟨(monoC true 4 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 5 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55974555) (.fork (leaf 67623924949019) (leaf 441898509007))) (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 762606125262424593148619816980)))) (.fork (.fork (leaf 708149458509379421723259224078) (.fork (leaf 466060649233) (leaf 133605898084451))) (.fork (leaf 451026428647) (.fork (leaf 95110776053797) (leaf 137996964552763))))) :=
  ⟨⟨⟨(monoC true 18 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨(monoC true 28 8 (by decide)),⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel)),⟨(incC true 23 47 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 13 26 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473337) (.fork (leaf 1049828770395719859609753681960) (leaf 139105067032699))) (.fork (leaf 124807791796355) (.fork (leaf 50064736314) (leaf 55237185)))) (.fork (.fork (leaf 40266702889) (.fork (leaf 139103322218709) (leaf 52642485))) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 57072417) (leaf 66526963769429))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(incC true 0 1 1 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 85216110796819) (leaf 56154801))) (.fork (leaf 45099130993) (.fork (leaf 443375084243) (leaf 57990033)))) (.fork (.fork (leaf 76424849481731) (.fork (leaf 1257824460501553204927940493436) (leaf 69827243663455))) (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 5218508))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),⟨(incC true 8 16 3 (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 5, 65, 69] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140202833862863) (.fork (leaf 4489713) (leaf 123705863954585))) (.fork (leaf 97318390276241) (.fork (leaf 67626072694811) (leaf 119311307448473)))) (.fork (.fork (leaf 107212249784323) (.fork (leaf 4243741) (leaf 87421577420827))) (.fork (leaf 58384671) (.fork (leaf 72019286745091) (leaf 625))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(endC h 14 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 822053844696854088489839919116) (.fork (leaf 141304224686305) (leaf 62126769446957))) (.fork (leaf 16084304263614980227) (.fork (leaf 53332287299657) (leaf 461630923525)))) (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 445120127705) (leaf 53331750395921))) (.fork (leaf 58219437) (.fork (leaf 140204578889967) (leaf 15971647750865510403))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 73 65 (by decide) false) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),⟨(incC true 9 19 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 30 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 5 1 65 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 649) (.fork (leaf 139104664461493) (leaf 577))) (.fork (leaf 4563499) (.fork (leaf 4522395) (leaf 56875785)))) (.fork (.fork (leaf 133606435217507) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 58384737) (leaf 72018481422339))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel)),⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 65427854876743))) (.fork (leaf 117110136348821) (.fork (leaf 4440501) (leaf 88521357615247)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 141304358904033) (leaf 62125695688749))) (.fork (leaf 4473303) (.fork (leaf 86322064891931) (leaf 4366867))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 46173003905) (.fork (leaf 443777786579) (leaf 53331750412305))) (.fork (leaf 58039191) (.fork (leaf 643) (leaf 53762445)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 123705863938201) (leaf 57629541))) (.fork (leaf 53332555702301) (.fork (leaf 4506057) (leaf 140203907735783))))) :=
  ⟨⟨⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 29 11 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 120406926254107) (.fork (leaf 464584073995) (leaf 29139004465157))) (.fork (leaf 47380054034) (.fork (leaf 4374849) (leaf 125909316690019)))) (.fork (.fork (leaf 54843921) (.fork (leaf 132506252353737) (leaf 137997098901595))) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 58384705) (leaf 1158785629363652716749034913876))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),⟨(incC true 22 44 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 12 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),⟨(endC h 31 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129454243913) (.fork (leaf 633) (leaf 110512261243017))) (.fork (leaf 437468783299) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)))) (.fork (.fork (leaf 57432909) (.fork (leaf 4276569) (leaf 99517815234611))) (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 4 8 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 26 7 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421711769627) (.fork (leaf 56515293) (leaf 1105924))) (.fork (leaf 54499815) (.fork (leaf 931005867666333557036501762104) (leaf 7129)))) (.fork (.fork (leaf 70926889590881) (.fork (leaf 85218258296859) (leaf 16079760531812474907))) (.fork (leaf 458677773053) (.fork (leaf 871577492225609516479219892256) (leaf 657))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),⟨(monoC true 21 6 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 10 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨(incC true 18 37 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 33538661785629) (.fork (leaf 53975463) (leaf 473711993635))) (.fork (leaf 44535120011273) (.fork (leaf 138003542139035) (leaf 56924943)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 4407779) (leaf 95115071037483))) (.fork (leaf 140204577906811) (.fork (leaf 841863304062557166928214392852) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),⟨(monoC true 7 5 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 841863304062557165278745624596)) (.fork (leaf 4588025) (.fork (leaf 4211067) (leaf 46734412128261)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4243765) (leaf 138003676356763))) (.fork (leaf 70926889590849) (.fork (leaf 85214231748627) (leaf 16084282273381965851))))) (.fork (.fork (.fork (leaf 128108474212521) (.fork (leaf 56007327) (leaf 871577492225609516479488327712))) (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231)))) (.fork (.fork (leaf 57842559) (.fork (leaf 62129454243881) (leaf 52615184480))) (.fork (leaf 55597677) (.fork (leaf 42548682827) (leaf 68727329300533)))))) (.fork (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 16404059292234702979) (leaf 139104396091565))) (.fork (leaf 86322065858587) (.fork (leaf 462973264647) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 54516201) (.fork (leaf 132505178595529) (leaf 138005018271867))) (.fork (leaf 65427854876711) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))))) (.fork (.fork (.fork (leaf 4473269) (.fork (leaf 41206341687) (leaf 434381398715))) (.fork (leaf 21441080778755) (.fork (leaf 87421576536091) (leaf 1010224360840220446634527490072)))) (.fork (.fork (leaf 56318661) (.fork (leaf 4391265) (leaf 689))) (.fork (leaf 124806583574659) (.fork (leaf 475457037097) (leaf 4588029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 4407735))) (.fork (leaf 43219853397) (.fork (leaf 440421933773) (leaf 1074605100974805312646807699506)))) (.fork (.fork (leaf 38118957065) (.fork (leaf 4473219) (leaf 4538825))) (.fork (leaf 120409073868827) (.fork (leaf 56728311) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 4399639) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (leaf 137997098901563) (.fork (leaf 1247920940039696207939779362936) (leaf 139105066770555)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 85222285795459) (leaf 452503003883))) (.fork (leaf 601) (.fork (leaf 52828443) (leaf 911196409186092210184163819568)))))) (.fork (.fork (.fork (.fork (leaf 467537224469) (.fork (leaf 85218258280467) (leaf 67627146567755))) (.fork (leaf 460020114175) (.fork (leaf 673) (leaf 54139323)))) (.fork (.fork (leaf 44535523155985) (.fork (leaf 89618989211651) (leaf 4506029))) (.fork (leaf 455724622579) (.fork (leaf 25840603766799) (leaf 42817151055))))) (.fork (.fork (.fork (leaf 88520954880137) (.fork (leaf 53598585) (leaf 4506097))) (.fork (leaf 470893077275) (.fork (leaf 132503030833321) (leaf 67626072629275)))) (.fork (.fork (leaf 136903762026649) (.fork (leaf 107213323526147) (leaf 4243787))) (.fork (leaf 102815008776219) (.fork (leaf 4227393) (leaf 4563499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54696447) (.fork (leaf 72020360486915) (leaf 51809779796))) (.fork (leaf 55450203) (.fork (leaf 42334217805837) (leaf 105015642841239)))) (.fork (.fork (leaf 42145980485) (.fork (leaf 435992208065) (leaf 822053845287203943693542834244))) (.fork (leaf 57285435) (.fork (leaf 16079800114231795843) (leaf 56367819))))) (.fork (.fork (.fork (leaf 124801751244899) (.fork (leaf 54352341) (leaf 62127843418129))) (.fork (leaf 476933612333) (.fork (leaf 70927023808577) (leaf 15976165094388424707)))) (.fork (.fork (leaf 70925010280529) (.fork (leaf 43756789853) (leaf 94018647187587))) (.fork (leaf 53926305) (.fork (leaf 139104664330421) (leaf 4571523)))))) (.fork (.fork (.fork (.fork (leaf 52228882915343) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (leaf 137996964618299) (.fork (leaf 4424185) (leaf 4571561)))) (.fork (.fork (leaf 139105067229307) (.fork (leaf 49796268086) (leaf 55220799))) (.fork (leaf 134702591025205) (.fork (leaf 747749031476021552104815771662) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 85216110829595) (.fork (leaf 15940131898786537499) (leaf 136901614280873))) (.fork (leaf 4424097) (.fork (leaf 66527500754985) (leaf 55614063)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 53332690051161) (leaf 53565813))) (.fork (leaf 52232238784587) (.fork (leaf 4424177) (leaf 88521357598865))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57465681) (.fork (leaf 22541129293831) (leaf 132503030849709))) (.fork (leaf 67626206978075) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524)))) (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 16480603444543774819) (leaf 120407060602907))) (.fork (leaf 56548065) (.fork (leaf 792339658304644129070137147440) (leaf 54663675))))) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (.fork (leaf 4276601) (leaf 1252872095844639916863203786938))) (.fork (leaf 4243837) (.fork (leaf 51407077454) (leaf 42334217707533)))) (.fork (.fork (leaf 53205321) (.fork (leaf 822053845287203943693542834188) (leaf 141304224751841))) (.fork (leaf 16516610251866202171) (.fork (leaf 461496689413) (leaf 42686259806)))))) (.fork (.fork (.fork (.fork (leaf 4489679) (.fork (leaf 44535388905489) (leaf 100617059377319))) (.fork (leaf 58203051) (.fork (leaf 4391295) (leaf 457201197817)))) (.fork (.fork (leaf 647) (.fork (leaf 136905641205941) (leaf 57662313))) (.fork (leaf 4530727) (.fork (leaf 140203907735727) (leaf 464852542219))))) (.fork (.fork (.fork (leaf 99515801968661) (.fork (leaf 48051224604) (leaf 54430859288579))) (.fork (leaf 137997233119323) (.fork (leaf 4243795) (leaf 1049843277800734667185862017064)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 50601672770))) (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 53332689936415) (leaf 4972718))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53008689) (leaf 911196409186092210184164016208)) (.fork (leaf 57105189) (.fork (leaf 141304358969569) (leaf 35737416622125)))) (.fork (.fork (leaf 4407767) (.fork (leaf 85218258542619) (leaf 15940171481205268579))) (.fork (leaf 56187573) (.fork (leaf 138001260109979) (leaf 45636067449))))) (.fork (.fork (.fork (leaf 443643552467) (.fork (leaf 1143928535577249675705230868558) (leaf 58022805))) (.fork (leaf 4235779) (.fork (leaf 53332690018391) (leaf 4489725)))) (.fork (.fork (leaf 53823291506) (.fork (leaf 25840603750407) (leaf 641))) (.fork (leaf 69827109511271) (.fork (leaf 4588017) (leaf 88521223381137)))))) (.fork (.fork (.fork (.fork (leaf 57613155) (.fork (leaf 136904298930329) (leaf 4432411))) (.fork (leaf 16228415060087103611) (.fork (leaf 120406926319643) (leaf 464449839883)))) (.fork (.fork (leaf 4325697) (.fork (leaf 129207986053219) (leaf 137997098901619))) (.fork (leaf 72020360519683) (.fork (leaf 52212482138) (leaf 437334549187))))) (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 16516663028424859803))) (.fork (leaf 4260169) (.fork (leaf 124801482776611) (leaf 58399683)))) (.fork (.fork (leaf 53332287348809) (.fork (leaf 70927023611969) (leaf 85214097530891))) (.fork (leaf 16079734143533146123) (.fork (leaf 132506789388457) (leaf 458543538941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53959077) (.fork (leaf 1030033819615609698666218127392) (leaf 473577759523))) (.fork (leaf 583) (.fork (leaf 4210975) (leaf 56908557)))) (.fork (.fork (leaf 48856629288) (.fork (leaf 133605897822307) (leaf 55073325))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4555177) (.fork (leaf 140204713140347) (leaf 4243835))) (.fork (leaf 4432411) (.fork (leaf 85214231748619) (leaf 16079778123998781467)))) (.fork (.fork (leaf 136905372803273) (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248))) (.fork (leaf 665) (.fork (leaf 56628003266567) (leaf 473846227747)))))) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4424149) (leaf 66527500755017))) (.fork (leaf 52883652708) (.fork (leaf 455456154355) (leaf 635)))) (.fork (.fork (leaf 437603017411) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352))) (.fork (leaf 57449295) (.fork (leaf 4243763) (leaf 80823433846787))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (.fork (leaf 69826572574767) (leaf 16516663028425121947))) (.fork (leaf 86322065793051) (.fork (leaf 56531679) (leaf 4309265)))) (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 54532587) (leaf 138004481663099))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 55401045) (leaf 615)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (.fork (leaf 822053845287203943693542785036) (leaf 122606352326811))) (.fork (leaf 35737416605737) (.fork (leaf 102814739554331) (leaf 68726792233005)))) (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (leaf 5014110) (.fork (leaf 54303183) (leaf 4407759))))) (.fork (.fork (.fork (leaf 53331750395977) (.fork (leaf 99517413531813) (leaf 58186665))) (.fork (leaf 54494462076) (.fork (leaf 457066963705) (leaf 645)))) (.fork (.fork (leaf 53778831) (.fork (leaf 29140078370853) (leaf 66528440279095))) (.fork (leaf 138005018599603) (.fork (leaf 57645927) (leaf 68725718556749)))))) (.fork (.fork (.fork (.fork (leaf 569) (.fork (leaf 4587977) (leaf 1015176725534081272640691126410))) (.fork (leaf 464718308107) (.fork (leaf 46732801122309) (leaf 54876693)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 137997233119347) (leaf 48934106603603))) (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 58384717) (leaf 140204578857083))))) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 98416693764227) (leaf 55253571))) (.fork (leaf 57088803) (.fork (leaf 66526426865737) (leaf 85216110796811)))) (.fork (.fork (leaf 16408510665058967587) (.fork (leaf 56171187) (leaf 45501833335))) (.fork (leaf 443509318355) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419))))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211175518211) (.fork (leaf 4440573) (leaf 639))) (.fork (leaf 114912455172233) (.fork (leaf 4530727) (leaf 53332555767885)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 955748349207967563039883952259) (leaf 16480616639220310139))) (.fork (leaf 120407194820635) (.fork (leaf 45631544647683) (leaf 46843117578))))) (.fork (.fork (.fork (leaf 4260161) (.fork (leaf 4276521) (leaf 4391289))) (.fork (leaf 72022507970563) (.fork (leaf 130304007577645) (leaf 1158785629363639204299945443412)))) (.fork (.fork (leaf 51944013910) (.fork (leaf 629) (leaf 4210999))) (.fork (leaf 67627683438675) (.fork (leaf 16228362279233740827) (leaf 124802288115811)))))) (.fork (.fork (.fork (.fork (leaf 445254361817) (.fork (leaf 58383297) (leaf 66526426882133))) (.fork (leaf 85214231765019) (.fork (leaf 15971660945005240323) (leaf 136905372803301)))) (.fork (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653))) (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 99513654485013))))) (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 4571547) (leaf 56892171))) (.fork (leaf 42336097181701) (.fork (leaf 129207851311203) (leaf 55056939)))) (.fork (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 1049843277800734667185996464168))) (.fork (leaf 139105067163771) (.fork (leaf 95115071070253) (leaf 4596271)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 452368769771) (leaf 911196409186092209084383756336)) (.fork (leaf 96218475782191) (.fork (leaf 53332287332425) (leaf 4210991)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 85218258313243) (leaf 15935627749403353115))) (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 136901614280857))))) (.fork (.fork (.fork (leaf 54122937) (.fork (leaf 140204444672231) (leaf 473980461859))) (.fork (leaf 4440493) (.fork (leaf 57731273269289) (leaf 455590388467)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 5218380) (leaf 53582199))) (.fork (leaf 4456945) (.fork (leaf 470758843163) (leaf 40133315338247)))))) (.fork (.fork (.fork (.fork (leaf 89620063739907) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503))) (.fork (leaf 16476099295160590435) (.fork (leaf 87421577486363) (leaf 14844816416771)))) (.fork (.fork (leaf 125909315919971) (.fork (leaf 46440415236) (leaf 792339655980340863884071403552))) (.fork (leaf 54680061) (.fork (leaf 4301323) (leaf 58384669))))) (.fork (.fork (.fork (leaf 72018749874179) (.fork (leaf 4407803) (leaf 4268551))) (.fork (leaf 1119161876109595754168954421316) (.fork (leaf 55433817) (leaf 41877512257)))) (.fork (.fork (leaf 435857973953) (.fork (leaf 4391281) (leaf 57269049))) (.fork (leaf 851768033450220264447797690392) (.fork (leaf 35737416605713) (leaf 4243739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16512106102483017787) (.fork (leaf 812149115899509319876720771140) (leaf 123709622067353))) (.fork (leaf 56351433) (.fork (leaf 54335955) (leaf 62128917192781)))) (.fork (.fork (leaf 476799378221) (.fork (leaf 15976151900248694787) (leaf 55827081))) (.fork (leaf 43488321625) (.fork (leaf 440690401997) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 123705863905425) (.fork (leaf 472369652513) (leaf 4522419))) (.fork (leaf 68725718491165) (.fork (leaf 38655893521) (leaf 52228882915351)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 4489627) (leaf 4276501))) (.fork (leaf 48185458718) (.fork (leaf 54431396159491) (leaf 55024167)))))) (.fork (.fork (.fork (.fork (leaf 137997233119291) (.fork (leaf 140204578398331) (leaf 117110136316053))) (.fork (leaf 452771472107) (.fork (leaf 69825498701855) (leaf 88521357615255)))) (.fork (.fork (leaf 467805692693) (.fork (leaf 8246941245443) (leaf 66526963769417))) (.fork (leaf 26941189365777) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 15935667331822084195) (.fork (leaf 4342113) (leaf 681))) (.fork (leaf 124805778268291) (.fork (leaf 475322802985) (leaf 4522493)))) (.fork (.fork (leaf 4235779) (.fork (leaf 55777923) (leaf 43085619283))) (.fork (leaf 53746059) (.fork (leaf 40133315338245) (leaf 68725987057741)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 4473289))) (.fork (leaf 16223910910703919227) (.fork (leaf 102814740209691) (leaf 56711925)))) (.fork (.fork (leaf 47245819920) (.fork (leaf 4358465) (leaf 133606032564323))) (.fork (leaf 137997098901611) (.fork (leaf 72022508003331) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (leaf 4440517) (.fork (leaf 66528037642343) (leaf 42414448713))) (.fork (leaf 110512261177481) (.fork (leaf 53401953) (leaf 4243789)))) (.fork (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 757673105447744466510940487698) (leaf 16512158879041675419))) (.fork (leaf 56498907) (.fork (leaf 124802288148579) (leaf 133)))))) (.fork (.fork (.fork (.fork (leaf 54483429) (.fork (leaf 62128917192721) (leaf 478410187567))) (.fork (leaf 66526963769431) (.fork (leaf 85216110813211) (leaf 16084264681195659291)))) (.fork (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 871577492225609515379708264480))) (.fork (leaf 44025258081) (.fork (leaf 35738221977645) (leaf 442032743119))))) (.fork (.fork (.fork (leaf 57826173) (.fork (leaf 134702322065461) (leaf 91818415939715))) (.fork (leaf 121506840682651) (.fork (leaf 466194883345) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 95110776053773) (.fork (leaf 139105066262651) (leaf 4522489))) (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 1228113899115955198964373520496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 470624609051) (.fork (leaf 89619526868995) (leaf 1129071441200555326253214793800))) (.fork (leaf 16512158879041937563) (.fork (leaf 817101480593356630685620125706) (leaf 102814874558491)))) (.fork (.fork (leaf 463107498759) (.fork (leaf 4342033) (leaf 792339658304644129070137147424))) (.fork (leaf 4260217) (.fork (leaf 58384657) (leaf 72020360470531))))) (.fork (.fork (.fork (leaf 138004481400955) (.fork (leaf 51272843340) (leaf 4440549))) (.fork (leaf 55417431) (.fork (leaf 24740957921293) (leaf 69825364353055)))) (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 53188935) (leaf 4334095))) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 57252663) (leaf 141304224751857)))))) (.fork (.fork (.fork (.fork (leaf 120406925860891) (.fork (leaf 16512123694669062235) (leaf 56335047))) (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 125906229502117) (leaf 476665144109))) (.fork (leaf 54628696190) (.fork (leaf 55810695) (leaf 43354087511))))) (.fork (.fork (.fork (leaf 440556167885) (.fork (leaf 139104933028021) (leaf 472235418401))) (.fork (leaf 51132995575837) (.fork (leaf 4407707) (leaf 683387635040034771392100712452)))) (.fork (.fork (leaf 54893079) (.fork (leaf 137997233119339) (leaf 4243797))) (.fork (leaf 140204578791547) (.fork (leaf 124808731320451) (leaf 65428391780451))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 69825498701903) (.fork (leaf 4972590) (leaf 911196409186092210184164016176)))) (.fork (.fork (leaf 467671458581) (.fork (leaf 141304358969585) (leaf 26941189365801))) (.fork (leaf 70926084087873) (.fork (leaf 16404006515675783203) (leaf 48933703852041))))) (.fork (.fork (.fork (leaf 460154348287) (.fork (leaf 679) (leaf 54155709))) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 4465183) (leaf 945862961526514563876414799934)))) (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 43433863553039))) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 70925010329689) (leaf 42951385169)))))) (.fork (.fork (.fork (.fork (leaf 4555249) (.fork (leaf 4424137) (leaf 16476112489837125755))) (.fork (leaf 102814740275227) (.fork (leaf 56695539) (leaf 4292929)))) (.fork (.fork (leaf 54712833) (.fork (leaf 137997233135739) (leaf 72019286777859))) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 4391293) (leaf 100617327796375))))) (.fork (.fork (.fork (leaf 53385567) (.fork (leaf 67627683438643) (leaf 53332555735117))) (.fork (leaf 16223858129850556443) (.fork (leaf 4522393) (leaf 124801482776643)))) (.fork (.fork (leaf 931005867666333557035696324664) (.fork (leaf 478275953455) (leaf 70927023743041))) (.fork (leaf 85214097530899) (.fork (leaf 16084238292916330507) (leaf 132506789388489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55974555) (.fork (leaf 67623924949019) (leaf 441898509007))) (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 762606125262424593148619816980)))) (.fork (.fork (leaf 708149458509379421723259224078) (.fork (leaf 466060649233) (leaf 133605898084451))) (.fork (leaf 451026428647) (.fork (leaf 95110776053797) (leaf 137996964552763))))) (.fork (.fork (.fork (leaf 4473337) (.fork (leaf 1049828770395719859609753681960) (leaf 139105067032699))) (.fork (leaf 124807791796355) (.fork (leaf 50064736314) (leaf 55237185)))) (.fork (.fork (leaf 40266702889) (.fork (leaf 139103322218709) (leaf 52642485))) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 57072417) (leaf 66526963769429)))))) (.fork (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 85216110796819) (leaf 56154801))) (.fork (leaf 45099130993) (.fork (leaf 443375084243) (leaf 57990033)))) (.fork (.fork (leaf 76424849481731) (.fork (leaf 1257824460501553204927940493436) (leaf 69827243663455))) (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 5218508))))) (.fork (.fork (.fork (leaf 140202833862863) (.fork (leaf 4489713) (leaf 123705863954585))) (.fork (leaf 97318390276241) (.fork (leaf 67626072694811) (leaf 119311307448473)))) (.fork (.fork (leaf 107212249784323) (.fork (leaf 4243741) (leaf 87421577420827))) (.fork (leaf 58384671) (.fork (leaf 72019286745091) (leaf 625)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 822053844696854088489839919116) (.fork (leaf 141304224686305) (leaf 62126769446957))) (.fork (leaf 16084304263614980227) (.fork (leaf 53332287299657) (leaf 461630923525)))) (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 445120127705) (leaf 53331750395921))) (.fork (leaf 58219437) (.fork (leaf 140204578889967) (leaf 15971647750865510403))))) (.fork (.fork (.fork (leaf 649) (.fork (leaf 139104664461493) (leaf 577))) (.fork (leaf 4563499) (.fork (leaf 4522395) (leaf 56875785)))) (.fork (.fork (leaf 133606435217507) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 58384737) (leaf 72018481422339)))))) (.fork (.fork (.fork (.fork (leaf 138005018534011) (.fork (leaf 97318389293101) (leaf 65427854876743))) (.fork (leaf 117110136348821) (.fork (leaf 4440501) (leaf 88521357615247)))) (.fork (.fork (leaf 12644987756547) (.fork (leaf 141304358904033) (leaf 62125695688749))) (.fork (leaf 4473303) (.fork (leaf 86322064891931) (leaf 4366867))))) (.fork (.fork (.fork (leaf 46173003905) (.fork (leaf 443777786579) (leaf 53331750412305))) (.fork (leaf 58039191) (.fork (leaf 643) (leaf 53762445)))) (.fork (.fork (leaf 54429248413699) (.fork (leaf 123705863938201) (leaf 57629541))) (.fork (leaf 53332555702301) (.fork (leaf 4506057) (leaf 140203907735783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120406926254107) (.fork (leaf 464584073995) (leaf 29139004465157))) (.fork (leaf 47380054034) (.fork (leaf 4374849) (leaf 125909316690019)))) (.fork (.fork (leaf 54843921) (.fork (leaf 132506252353737) (leaf 137997098901595))) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 58384705) (leaf 1158785629363652716749034913876))))) (.fork (.fork (.fork (leaf 62129454243913) (.fork (leaf 633) (leaf 110512261243017))) (.fork (leaf 437468783299) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)))) (.fork (.fork (leaf 57432909) (.fork (leaf 4276569) (leaf 99517815234611))) (.fork (leaf 62129856897071) (.fork (leaf 16408563441617887363) (leaf 132507057823917)))))) (.fork (.fork (.fork (.fork (leaf 87421711769627) (.fork (leaf 56515293) (leaf 1105924))) (.fork (leaf 54499815) (.fork (leaf 931005867666333557036501762104) (leaf 7129)))) (.fork (.fork (leaf 70926889590881) (.fork (leaf 85218258296859) (leaf 16079760531812474907))) (.fork (leaf 458677773053) (.fork (leaf 871577492225609516479219892256) (leaf 657))))) (.fork (.fork (.fork (leaf 33538661785629) (.fork (leaf 53975463) (leaf 473711993635))) (.fork (leaf 44535120011273) (.fork (leaf 138003542139035) (leaf 56924943)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 4407779) (leaf 95115071037483))) (.fork (leaf 140204577906811) (.fork (leaf 841863304062557166928214392852) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,118368613908542942973959,984185451737702101558333459,120139825651574157971477,984185451792022408108281879,120139825651606370488345,105970996679979410755654,15575365796859976,868114404225655702935146586,65212574134726567180014444449911,127596536662731886716,955101107435453978611842,958347734392426859696259,4377205967072447507495891913149790654604,1611688953327247546187051329411645689663629,14383355602768014,65225454111869689598231128936594,65224772192703983350294616576164,127596536630518583467,116292382422731106390188,8451416384296620163979120815,8448998237527640862274719921,8448998237509485726276882610,2520761214370643857659362973193361171407852240965831,38133178422389894449331625460338891,8451416384296690532723298509,559878120757257931113495510918467821,65212629745314269452956480934133,1742373333691410145765760613403923332370680,126803903128046244098,8212023098997335974059544843,995061060593142882734348,8313575523995877288760840470,3822993396831870252159535780119,4476647504438383016675815592216,36775956761,38923702554,40534511899,45366939932,49125495069,51810177310,52884050207,53957923104,54494859553,55568732450,56105668899,56642605348,57179541797,58253414694,59327287591,60401160488,62548906281,64696652074,66307461419,66844397868,68992143661,170744811822,968393193505261845844271,971639856491031745892656,1895449268529,1901354979634,1907260625203,8451390126077147916300030279,127989809984170758473,70363060031578063471875343061331,15624128417436003,15575371702440292,1038482444534174224814439,8507328170868614942659023234,8451416384314775299976958349,567325449876820817689173205617578415,303476245283290184458277300,955101557795416715661749,65422842598988617373563435979196,14334971185566141,35977850630873488849076213317991452792426951,1761687081416,65232436786385990002377797505485,170726461902,145238757839,955102134256169019085265,162678575570,54766539219,281811021314179117142555161706762605012,329669071140211767414142190870798504407,133426352600,121467850038112489945,65205003841244140372122434376156,118260847290719539678,121467608145554379236,8151543170090469955816231410,117432083801528930803,36711271961745935539939491328693723604292095]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2874079424413749534062667277346842818922137143260506732846004725197783652112533016743157146331371036345271618709925464704542102822193403073116863376916310093858235339140105446750332175304128000423700628567765168744735209023225259456912746072604103200122621748176776313833181065158170487325045089425859230057687128141072510158235727376559275962230914926894904231309412693481608056647095992273797480434542637984924049168949253150448463751110921661584088498692474710073072098898051078164035890132116122747269560937666593587654166654655259767628553747139598539670809961020958769994801047634087738757339089959601772574769792395057595576628303059352023805291824563434060018557687736620422896117702698115848577045551539307664644891901714319721382633229320279563852289246696811859190744403251206760561228759447994780494063374505613042877785884249361454927188381806095225593471659829594194396607754399208711807487717428767810318828484108796003740270898544935677857000807031274900972905623447526187744308138910665232979702344124758661610656591697224172162530511525226329842956421448266860595583466301896716039703871584757598495267507210914611080675928678475663685246923616460801445787480538256361854131207584524204126996507213045030732479640794750970968526989333061420114731678793129695200693884238010226595326765375160957515767395151318109939584389751083525907108925034294632737059461403567939729030274970592012663713283500498106725314455069183112565342451219422304489440779933841397553483655101863610944241028747097768259027400729269535030385883272726175863163661096384767190042808517975029048421571058536743524712441106861865640046802768214312332648542159220493064686098902405369263834166638925032298345011898780020941723462382420197480585382917820047075076044239573420123484928197420015178568076679765723898420665924594886441202153075919038722331851192191826269512038799951189940256204455956188381604071613112960156916310309050989871008198888920647216543011272950981669258157350973027729997750242131293289862890255914758455297884833403501238457549333924784885650496996056347937717273106871067644359696657649995947312140979407673961546408072980981832099305535005051683694977671397771214039929474587060081817823418029265124625044979302144588389403321858057053244587805853976560606023539685729841355843228762440286431408717243868462165207869086573977461290733226298377295275203918032145316777483001915236660052078938800802876732426754103471804286449841765622266668194930827049112959228237574330410839467101990555099436780528993715549399491365850193471748581198357854563045217082892557672279991416998784766338599899390920649153060435614781748699978087107638912531548985439233832668361834928284565300617725082641838424274155497207111434748996510148721058695421614289354770605122525910408056627355948840362161756810009588477025002190324244419274900322433184510907680020502026521462067122863127748952022073453619143447996419616467629062336839384732589446455053481724803567013992110258156569287326769986489130471381603500406398786813902350478897567957311634912164260230553580265044358211975016267889638309760638552930114995526)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [281815159004974887521045105129060307462,244597424051107799771622916636940866080,252573684006177816238196290913606439476,65224772192703406889542313153079,66770408035140174480832569905728,8153984033592630577723019843,567244319581955947308330195986780765,106551312390378831843985,148461097637,150606221991,17336340923218587946995464734906948987864819886379254256335,1840079803088,4511460428695014610265973698532470788832,15324652449207020,1797660381935,1803565961968,15320253865825009,1798198039289,1798735696639,311057201673539447808240220712296157953,148997968642,126769088193474859780,1846523040518,121503641340619854601,1834710438672,8153961316877604393518469912,15223485031093025,3070233959825051595825392325410,14682447462109991,145239020328,281811021314183953288591506789509632809,337644682622688423273093138116352283434,121467801659600868139,15421421283808045,148459787059,123125328636371276596,119089606531404501815,126764729727234609976,38682501290526603175637321275183071092642622,4721985020816235739213540194724495856450,147386504003,3268289863133344097525284803396,70581075010332554258768285504328,1051739546661867618931532,147386045269,122688934743,15025548778312538,127197027064102097762,546815377375663097516030065100559220,148458738549,114098475894,14928779943711609,122296565148254540666,127161046494980150150,1051739115552189626389383,8398524109233535368553403272,126372767029025149834,66750630008731279147534376866699,1051738754028333201691541,128386126751916299160,8451413137669663191098037147,121503834854666343327,126764681347112178592,123918058929422537634,8451413137669733559842214819,3367337155829698736964179202980,68800059097207241285037682955174,303082807363423605350829432214898611120,69235813985132034476676201386930,20402607030,1870148244407,41945271053836209382297112546186169,15122317612913594,69235813985132070505473220350908,69907439983678096490954147075006,70581075010332608579074835452866,576414167304310370235277370358830021,225985960004830868458990729612585735110,15623750214063049,145237971921,120674974606304744403,69235813991036703948119510979544,4736615763168766612058005986942802564059,65443336313468968690506807743453,118358399674219322512351,135576196064,141476008929,86176732130,69235818830280045900932190639079,549169008486529847832570688017601522,147387618291,14590089022247924,43893531317140859200334999466349558,303082401606292808860307489078749959160,15623756119839737,54762345466,334986226591506927531424716490396046332,46710264829,294762506615018189278989390706736351576338830335]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 6321278732717492056891084745318709280305684913901363409023571975477015389077743705984730548680374919541635808263939877964118885596668158649665355714919214079638848269754806009657041017007682414525019094998623556301079285416171083185737960404560878926584686794375019757987723521816658481608886794874548309804731030709300218742350096498409617161352196175082980870807787550167398653267766620964561024326995933087758573795768968548660118846484539211440327147908526925798350309533615606175423933375175755245743542260758515358300808716526565689740299657473646589035959738217284529084754674891539443430941499641585014181226363488192926515652859235288111953841924541486553150539780669924647585752159318859434222388279888638743207441745430364948606080597119343822243420818208638161386436587808586993134783238653957194843988358585451262623874595015636148113026449811899981167050329690607323381088209942028952359193864803450170975304740683055869345841295664740806868677685797779592283004300442757556779792989454540479426143232104462694290668161471012710575810631799062596965530865869359329346126015637616796778240050338165844630224107128396451988153699490075318065404072439322767209279372398080036538496962441994711304745092069392581785281660211593822657247601117214947085800160833296036195602317327847021778453184684882626435275932776824625012028781562902859943658132970602578893420479787423715407946721517844587810958623214969545873781515159309941402060360863885479168251180916666487802154656584731524293625324641976081281595415974438611256159714748495027879349058588586303912399224291611983699576847298576426588828242910604063567888219697441082177750480541113493832679224861626542069436124616209191304404775403194550587947720353983102959917877274440041550754608296250665564446062341045344411772073604602906736184955266908726793418784699122550918474860815375254323677106040830228333406573676182103695770195455633762494595701354464227669763032104701613409673112097310570996320208291755273001053002055605381351345053850441575850571037053000541770933182846837326014093486829835837516912281199944295448081724712628050186824002310438651615820114945710445303692557134179835990478727136953096093713142954946607795882135741053488538328204260625992756946489127405946066924702848797836943463886454508075517409231320430601765554905150159829862674238862392891151778072635607019534736515290713611608137723237252337270393477757139355349416507714602914080787806313068815341160175203225388446693825312057438495840029134110861730747086808783020603213579694597049512621464567536419346981257907030193238422911404774720574120538327887197360246715686070167225902593185178835355610579183983850627419162137517025343586366891746220700363292759634884942536980891103078506417569298412609870364592117660119983236672749948876829356155216377484180404603496145686680793542568241757368802140871361946137191325092870876469324652703866550266687003694459489127755122096307812753490626954258090399047801759540956194634900814777090381823263598307608000631187577485745822179282413503238828986802615770852251373361747395834660963162016729436217047833602127379053298465563851953489479170694226465510181561557398954959133710869517620040447699472484257)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [14827588903343122,534384122227818504825750915727332382,546815377375663098038447621875536928,1822360900654,1038482426519775446144049,196735561082546016637584678490133959745,7962950731998134565216293960,1798197318729,142011307084,576495316749756603471949587488773216,4646336825053666954309271387596708222049,116157129663065461860,37484250259842012524943799266415741,1845984662655,1038482372476579113145472,196739374185455023465907422772568724609,1845986104450,546977864433459540506284932137587846,1857798706311,140938351755,220668398865741642719013741211863618701,117432079554097222798,1031663868564554741027983,1031694024579704590013587,188762951406608727174109169737261257876,546815377375663097498015666591077531,36843219267795362675362925625846749343093931,87698662417539290579647238662725874018695396103346,65442727014413161053036656825526,212692057483891333704593056964220982456,7932994252207748413214790841,8451637450077511537241461949,14836409692427454,91719353473286730510030077270959632188551960040641,311059554541992192645243296406311113926,65442698000193490301936463877543,126335402425901578795333716609490263884017188909022855501123943534060290764609755245811112,961890536075294134080941,21125782202617837275081437944287937717476386367292413402,66769769722307417956628325045728,111273696887646986540514,64551332811331583524060514063847,67225283297370470071189391906286,955112204304935819515376,65205679630777304949831095129588,128386078372599272950,66770445511840582534336985798136,66769721364094041750743925495291,8207183557354819680777377279]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 40631999661391969390759274142593688375455741787648594635452912142400467841369363863186470753554374281787898969115875082904534543356124352882430526274674393430638345344500616158679841249332478721127181066673076292430578733322430220112861194350916565608627080066712365105256471796757614863505561415631522607708183219507813716390942200766367779883510479738738535239864061880833303600724438890764119140341266186289387705930175696772941497099643627968804817300412956684660589925827234524190823344120763510570284213021889151803053807390625890626887419122647429997667751237989003119653206098431372186074741557143325348523563353070113656402235626447100451071973029046325381942692539252681783557022351073786193301980647056433809937311550966766713169291008226446247952753739016442865281881177294817320323197349146084474256137983867661866048559721976462162307479353908715897041985165987388998739800291433589367270563862587125401069186999376767911782583975820288194617979494091379091359371643623703651650938613677467702640518319198226924726202602899807093102182355272840805626309718710928565224565305658416672196908436145601567924566019970373690003318166609373757313072996452533014623956447991702923599472128270818099567030657984109728568904914624125480062152886990133213800597287319042786649232017090612639779623448053008486777825066566146656901666943836241028839484871771875431551081492908160977435451268755116355693018780380365015449086249642718055360676873758627800498987132654975486873095356963512437119192539447361558746734001671567090787138087093673133252981097644438708508065375909814807871138482987232874083375012107968911471159901933077628827490180810531520619361098220396933339720317856815017428130002383581579501462561963221347735000031340255486333893458344131790421455375141819235873121969240694912584166941801902403359635322500982430263297388950364630495105979640454909514710348619790100761013729948085397195257952355492879334525110897714359787178117393234941330633082888635884290661904046545161307661064366375125466356343278281086206156244284777115568020281319041680267402286797682017155727373403554408000614155273804183897855742467084820955282175886801041526089455207966789214412267724367052326766879435130621211820101934487165102568486475314465983130157335963511664536328174583526209632863146435023616306925163801488132000105962162707958885507971605624998564431835147531665312804908095965994518569447141020029174111758606553610956313374128611532339129715860515329042906405935454345884135718205272968918895236920938765567128807144674882949029111315659759572861729474237869373432580693392454006644690015419473271838424226814887910303331184874921189228372409166707188848328772980767231622252255386247360235995992499562147832075718887485169894910492109927772107277205481909658453210313022889300218449950445124139145518859617184280072772956236212164235200908726680292886663474963382265405315735938141657240036918537186863393970213129348318900798709426425192133279758345045996)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [67225283298551061691906803209728,8203793488227470559649306146,2472506591164653256699623586803573708080684690675248,2480179474760683034263248623775449149475219554014787,4337971620718603565688125331012,536268841294414286493359823892092487,4393114347883841830673977110603407398476,274454940333379726998607443,37971137029051781328765050830296660,123918058931033347671,4912455596463784758257938601560,303472702211391326654404189,303467979844908465599125090,4480847938865397509985315838712201975395,8451637449356935600889206372,24015571421209230546577961925252710,29857420400348812579478538015905383,3723878398533908730527935633000,40891873363221060489675868710016618,37970849813664483375029323816408683,212685647935447449148467005128031770220,34400759437766595860423767918646893,36997363477330665144080504037938798,36997413008230420575052420924675695,24015403004543931401038843736168048,25962752021863695240988312024290930,25962128096456232452716146101065331,2693854246634682870958395889271,3248480404358026903089244673657,3486193907448908483640414967418,3486193907448872446047302981243,3644650234838872628229737813628,3644650234838908665822849799805,3486193907448908483642562451070,3486193907448908474844321945215,4991683760158784831759117457024,3723878398533908756920509666946,4516285765982939033117445461635,4516266421989107470946063881860,4516285765982812925730270484101,3406956072347351475513652418182,183448148714831217870830496466577004167,4575694797429831507103957063304,4575714140242945341170752362121,4575714142308998702820923479690,4912455596463820795857493038731,4912455596463820787054957565580,4912455596463820795857494087309,3367337155829644687171580991119,8451637450077511537240413844,1762224019093,1774036620950,1810011362967,1810548299416,1834173503129,1881960847002,1894310385307,44785719597174923942692205560665756,44461201043516497215909049540089501,38803181887362579871762539768573828396357278,4736716539004507844794726368940751525535,2918428407213271075427887035313955492239008,356253467677403672176368504069425141409,146312173218,5397653126802873961831221794468,44217990394058842542234905365321382,44218069622222537542325996582737576,44218049870799285927118155486926506,7883151592712914041070687920,139865724593,139865790130,139865986739,139866052276,2836696833287068037537697261465655518303926,2836760639152245844196677129530331121489592,42269433000960491897992718200411834,42269690494910352269497032258492092,42269789607494636109080268566763198,138791065279,138791327424,343618012935360884847644034714212701890,43893293574614250444038526504081092,5556109451831402637018309695174,45515886342906384077954306606962376,142549751497,144160364234,5437267208060006130627993769676,44542588175880964269109152603313870,44867027501375695995801217406473936,140939925201,140940973778,142014453459,125539552712201344725,126332283006326478550,69235813992955435547764557420249,554279670540058541479223159622309595,554279710154139798683449550432212701,123125328637445150431,124314472455802132192,127989809983096887009,8615846824533484254498002658,118693294010553800419,119053577582696928997,123125280256248846055,557849434051423121280177462063503081,557849493472545007086517048278357739,124710789224084608750,125539504332078913264,37687097604442595086082920366239625613776628,125539552713275217654,127125013299914675966,127989761602974455551,118296880485785016065,119053577583770801923,119089610778836276997,120710959421247788806,536106255205041478798066194369844999,7991968198422224904444122889,120711007801370220300,543652193074331871110774166021543694,2967424424514961720574726897470906058250001,4476665639506340921022762555155,27422946905149826026989548906583830,34401264526975211570229864595396376,34401264526975211570229864594413338,25962128096456232452716146101065502,25962752021863695240988312292726560,25962752021863695186934120842270498,25962752021862809743218582783792932,25962752021863695240988311486994214,26773998937976510772478590708946727,1611646414137130074417645222943598145804073,366887292624202845604939561667837630251,3005544026357473576047363135114132470994733,3049100169323353699370675084865398802061103,2983765954874533514385707160238499305461553,2967432401262328468139465179081774431311668,2836714115766636157919455234969257122535223,40242806535668758144696185444013881,25962128096456232452716146101065531,294816711861425430090342651669835261697815844677,536268514478243915729428002826721112,8615847119627069160855279449,536268841294414287069820576195516255,220668399459952862018772237913366632289,413067244751843924883012534374472084789309273351767702607149242227,2447661063330048512720323292452462393105862191322997,2407469768303428076839559611747699690166747995936636,64551319513147405644548123236225,4393631044447306821267556670860109387650,8262774666142148477591558022,1372732979489838561753314787516520535555443749035060507623659413,69691375927705657841269740214167,36717958135058180939997851072560095790471064,302791629366084795840906126391521210595425752989,65442649639618210278676862441387,1051738321682768973371315,38802234160703069720050854289918312078743488,314843668570594936916512836485870082025596557255,568949567110239497726448377653204936,304754094943555490677361269599514266407952029641,4599149231114205817874425158196218927054,8478009210553279853588748241,565379863012743101186143503030163410,567164715056655078543100153860986836,961889959614541830658005,8151553195445514046972729303,995061853231101384693726,8337787474496935696628675268062575897940900974667487090657,4601143073207005451210001302069521160162,69909257002875334939249959606244,8615847119681389467405228005,7965372125988961606546855910,29856974733472189069246165476153320,2528409028792560293320914531654972092028877904386028,4481356459755930396146737506885061154805,7965365632212632336587397113,35977481770104668449321094406041303607515132,281816538684202956434923952141796218878,8615847119681387251202103295]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 25812551394603983439603150020191966331063326580713682211763752601999844437996321868155331870936482196013332608760975925043086670279132194888461089451407020504981162744656486263489003904008151455782483386666081066300923073507853221006792678272210631941189193036863001356155604905888710505661987675228885206492160938325149278017084855399403011444326705481696723266089611058080910120789105577971202873375873686637052680195292148898027482416806608045638392904708108168662816383832796850884249374643736593236044366478357079318496386940328209447108464327523963430305919748018415766891777426445607182277482225160772910552115691448002747407241194981895526452416769894379677993332785861127994895258327863397459027570663641399227653783346866002471019302483570971166676661192395055181858431893140244702580280988769233922497667511747563183205803510647055493074713968354685493640578418061663299940698323688238790266986386422354639851743947023845120557220856607174414607564989067065959457932905322322021355246998549155144198894024912079781457580847321751758454075806854993276025728714823289448044859074376184668306775366808616842122514158513424472085475255709464918876331870384544712874710992295985917683320095253321504115461404624451810346546271654185634724006519401821433580781206775386214420606095366928291549212283734634557332134034291870901779333499700159152442948811547243357595277318833860779906646811939640715105031542031750978720673485426414869040368380812115169676697819625201233061410046313719956473107616961257245648687456945636078178648665243901200483496100559215391924148923993032355667021419244340179738111341598266359901428541420111495770613886436524952886991421447756649150907188052611464284044482213076682437001022301115958165251724258344144230281484497786498506978991666622858667993381786144419269452401631717720649597459536433641360997073538293389374737010424762070067985954287364341175227530113750667352035094032051955584321951566172672866026084349590335805752513971275088609333531766440767481068260076520523480463351328467741179664200594299043797483673788151967079539093366255906276690829984688531628788577238713628101778420874972826029090906184816262956616961798228593452848577079969823170614226313610948967636829946923718202781870468284404892838328374001643120453761361913509334195984938839445894989240305444710264513234928689043704451421522390491167927388998000090115078695028722066667641449566001607605915570856401981270472732117922046781242260817110745024292728694586131489365494857996316701518447222366907083816227634710552204214735379625728807401412194014735434691868629992043897317352551234021468740056560842070252010104155747620002945493742791038551768378580936408537009143440598813456526888808992380113559997496233192780270137952705711156120031684526106088882018763107298199549759519511602302119141317262662883980437590181723079628040988044082603401487862360134019340243223025624459991660123334234949299818092013984615207855338554156286200295149673658037974722404507626724447119963630784346034072057493324726521140758504095631096876332564046154234272355562360512098477755802509463687664957294253694765653559256792480359525912791066174703881301267326949032617042516669229597498146985890447811744833670468371681484297745002308935164813479313680856500839070390508141198461775179190888001986181210464334445398368283307831386020483935013338090782869158985037658419458526562461356088932008263811504046298145328714205091455079692863382074565077039199225420857135574413639721796299004259969628110030202261363714725767898876266155782962584737385667035358855432216317810669)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1051739150345117590460416,8534839054684247048303482885,1051739150345100408494087,536331471165347983835383558224058377,36711272116292271491197582010808023988148239,174749193822650310097150406308519949727521050185577774815256,28558900526089675608296515823441945,1017796322570415821774348220733730021187127873902843930,572681550304903623136531133438466084,37436649112988118011012631721213247189260325,70580908382810644895949970020392,169727697506921728577482443953664668052730726462192124794927,1393962083591657975272665940582864705296433,35992595762466486037411283808134882140461106,281815159004983351772886099363722729523,8424816769656296485252339764,8478009210553350222332926007,2528409028792586879828020804264611643439141963798591,171395052655384886308942521203700216326190586977219105626183,22068053987224314990913578076608585,123088908409454270547,171419572584037848500847043611408813280637241971857168930905,4601143073197098299838614790882188073050,529029348126754341461529853692057691,64571188210913269085731784071261,120674877847670691934,8262800934485543349654034527,124710547331526498401,3331583600200714241492765908199968327780915612106414357214595517939554189439928265670236290,2448391814148713963530388027551967080981208395520133,37692564055630341990399714064117582786500746,1404269138608434763328838785127273004162140976455450379740747927,70581019603985004606715928287386,174749062826795983880998174635799780734687766800742930815169,37078542594657232066190901764167874,562238000335197781888638534757396687672974475073952504048672226231200527340626735056987495033316927707397,38052048783975287767635836455196935,1041729107541934894618888,8533844848983537246489581834,25962752021863695186931921819015437,38803181887768465757996441042413848699214095,2415424210763712664900197061250953437433021700610322,294817087559744044396636871868980779003093817641,8507248038050211569595914608,65252272841234244872074148288922,8507248038050141200851736990,19784839833922971283777478314620176009991482971875547585,25962752021863695186931921819015619,4605853698745940261830270619754900015180235420645019444628330716985431867447008001938471859523385935955859948,1480962033854423930632692080680104357894638,1051739150345126180395504,1431553169818139005822334003819137505300144496061318072610429439]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 35839901827531810036505655087485826259480316804743795288966033591453235646067979123774967278246864486464962028748867113226115510351914434978998678719429913452069344203262025050965110557502487798308791795377329329819764678864842434673561642670625000940710291640693758521665317721023932936820793891749112025934374869934699639697227347670992834035940451615200206735333286224902467968607358415476757779647359816507900229648525143856872860773402736510753952944784004003712933668298001189070884996805230839283910782092467213841429223689659824033389036551068676963157172386926046469266310707371172700887613305360989554649028454952940874875712940445341481653230275564292333821861812440150179586483666251370389201526018919707252579723092017059776218534773958864259780214666075917028167369347937373976561940317743114220724663452943405276096670543733299297972884562838016093515796827207371305076191907777206643042109363029825544337404983071145754946367253385745944940469153673425004285210753301987544598678424585589018926796665361789767916880887016744671957711336775320341694939331937778266199099161762885398911169351630909186168003208206054104111884979331474470478626480300544228549674590908702893607453174315092188030390820761765538128559056508087394013139338657122767083357879355793524751775589273783153671596627939128143276254612922122191395407207364044712620175103984438352980959479198552748428382635200331469525525758120026320579583156721437601965534646683245926312092629770890379795565231044787577125959282867196449491176264219341177296047059523648028492056653888425072577665585600666473211190303856705589558004072405490534477036097613626449169230527164661668233797196845091623104170866879757385085750829243633579829086287056809196201494120343676172776824864696315821840829493459298683606784711073972860419613212305447880117825283506544829517159908876023993606152489839742539733450244580872429038879901763199956680918162539081566907515253261631313021004749041916010834264024584241057160415913811496298913939375226737946719044197185800881634379727193974877338002270435507797990102736091527417038569004810848461394041999263137648046002629060870854692901656374058205650751139630114020110136569275619904121957243995041803423088877021287835587781293364264645926358755179672959914906057061082744307669237491400503242011825927364579566473813288564814335106490637363998051696339539438567603369887661265106852989448264523568822964255489357004489823421123086375392630496297503110416195599983070043842511785579824319713514159780207372419884857562979059841883360304609777570369213019918679335604509216139772758455272632051459755832335694569173793625871664996668173550562310674209199173442245176637253694416705399640961166872253972109319951684449457327766987946278377479366377059027103098142463505502710024112639242039660954926852214563639350081847231754712622875481507738290730062516272379779913169848362945743596998834329759115223560606063183240360061150954596)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [174750142718664865196536568658244396543790784872614413310464,66797440565925106888756683446794,4646863663891627600460940204167673256460,124710595710038120974,772093265747469669173942109126540552778018085405069002930394391855149652514,567245862637950685594807562069449252,15239491527287241925678576194378715024614187056545101308330630002330138100561606711855,1050917262887837749094158127079803070997230304118191728431181516951727546734661018811256519710923124512778352695890,217604701989407048552854537610014058680566412011311262910958562008916273930103232632225511938038375,562238000335197785867952956513049318070573286897750206666416745611742893588792373957057066266297072982716,37212347230032150723200470083949754207968024,2407469768303454663346665884357339223562613545868086,562238000335197785867952956513049318070573286897750206660935980634611714746220078837125639454959872351084,578212200710090492046447740239518614,1040578065088466581887709777251264890293413488117386200334082775218911063153059107608866289516879474678198096206786,36997363477330665144080502691765189,1050798922408698304095484796808492085036552458570235208411400905527019236830357883554820307557849988073793077222377,427195299571009310696351603684672735557106281673368787184341186543998998413228650896379,129111955490669918883712150807228254856738817045693367115095990051045730098216213393113939573262938583836236799]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9286162544649511202715211474955129369482954331916892178091014702709170216237858497638266511301926773118747962810217261800647602491258603204909596298770824895410380002172921468494433817992727575207532542420259811593884288085727885249185086206688589060269346747230055745900060463664804967400943303405164993509897265012125840352018940967388883859563815129310411088861429667361269470534284844648570481574099821312894333796039165782886247200846840559397792448917428662038961452931620715786568411257553266168874419300219379744232101855760619394730296026368264176336636433843785347988822296747301869378714072882358439464590800990163871761336930968267228770330197923631951911549286878845422694824572051050886865740445295576341508570738942673983878623259018288988579661768961412248200866587077561083602145476512763317874401619111718341668425178271913907765134181772302981272398701691115904119334847314460352484133023644252679587919522256440435485456823026769523869651919219551719518771689837617195959004086586725527803938872137634759112406201428797166696396367081057623850342741577231786543283481964103636134164385820107596393988399831031210126012445883929581907799709020184849601276082166997497318956627437242420724906983482897436657085203042914150142343593318885140810726885488328616068692990336470462651881815963808861486745567862412137145847002912488157973036962448998656870039049482571306979079679628667566093090329663718126189970885835315873559002791158774721915869872629448580032953618644199745938498159233215800282764318096921651400189420502059472715473079434870676611762880381745235244565213538265039921116545535921398688536046646639517873691464571988862593735243288662927170289018517859809997767199095181406109310925879627684147371383853419067486144872680900603678355404614577386771585145615837579573469823542125113015382705158763269321063119003702048356293699356648351021665467666940940143799368420491762235160401735290105709734439106778122380155292641018589207725125744460915203944889605824941315721017462753360318498476232924679453800238008673471415501229888477324489530792351328690209167501771495019115860193994449870110693193421823490169479925854580956436112304235728665214169430718802089769167304135452332700470714793127261718417151995553586825419257450293537464950473783198817413935382022666483825803926235962316486357013838655688287561498462894309544198542903446717255330967760839408368087136147548188118024616362752363913001399328944432783384845156556177128992151350267501697190380499220656651610725688848562406209808424508306679247034160635500198331999620562554097241298053151461486159840194577638611273311712394002077671065434009027849373008444134790406896909755861733790091257485034322323375077172556454446406564981124442684801953685749475462994154996512165972163715325)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [165381917299370792022037879347775540821796463930153667501077,93546855044312939084622027855993794791039600729319,15505821482665338842387643117476476584276757957300338121122789127693123657347100295535680111864629344443741,169746464599756843490641785119911154626623588884836385922413,4646878104967265400450282054610588900719,37691523787960124433138930197773437018152309,5709426375458438751001251292861881176738372987,4605853698745940261830270619754900015069807479096370423993451278184978058911173927639790371722910012998262222,4605853698745940261830270619777133906448793248442481112786894527763148991570931477342801948142274119760715259,432719743682891614682902513399049038665702301175015701988557524309295256292146798501375]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 374202414479536258677883622970212709930342617755383746932817390500687014628271409217656100430517856627575856659068303220377080734334049792467686875384045490855323917113093725025974163184141343871289466681255120992153935755281405676367638795841267342136901991974636184549241883796557366097043488000163749126858859767287389266364069524340439033537078179062591986869394025019237385882936363057006365383922557212376190832890704687036794319993095870651216599438614929881883698710575497291357530598217207417629763937700135820802989821366576874245173300219479413027249520364605175078707984916560695875682622134873117240529192748316051361948728511158284420084406079585973517245582964030853248929851602969541105906750991527995552449152854886632612573764754019748512304549771768663809024906232599916967033116389208819935603562488240395924641466206241141939283537120308682436872645272945124097412247852407777384654802099133088097220574997651445444978905876482417105477246007434976817561321451833833273123482408233041706244900604814850937082320926904699660498644533577749095421696695716927746488835925288993793515419622659068450263743229184399312250187792261807375182466546820145438542150042245507454509919606663493688006114463991372112813957258251731783992749983287874419247540108515844216496076535242647383122515806234970961440102093597458447108368073618267886385108256371470360194277271621202812383450087707691361393109953221075985692852441264809151347647655002612556409049841465748449793636305896854474106342363187909730540171140149599981415435830961051486020760826218748156647353620042089262438643576806116221183874092649933187940068683627766003410797096362259693082615638821086660208286369279264427217603002355491061303910473053255156508371987828018194928659187268419705518949256619479712443834121102946308934938490858192921880627915089080733348175035579569860071596294596597028466544563997677671376306372636449532314411950797781405998512788487179098581763561948985618242485708078093757446841383001258152057140678501304371233110971668356060355745057781282225628062537375573605322703788839806141770830116054324597158292927586531945727377403484911521973970637284984915099225030841476854854880983559456398451674621575553697256326130531732258523910702403763787368117824242514546784092702647234351231925532185853738940761589555043790861161276208600805482370712674169073528410432438773268235783070161112967816662719618167906882875570394914019741584992051577739059226291806705780330162324415939946959130212548125097896683651396690571118518388723072503301847948089456381261753984780487502026898743399795079943114294771606158354185480101725958178966680986351609312530430670467610005136837371698675097455499630134242610287677913892362613495644896115763071847550857425946573939973494960732872398843435916)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [69909253366503371418209307631169,960849641933432878876581883946120675727643201126768211,20721069747036185172961045594690267210692234363556437607,8377999072301354793726696916118999094822604759003969055773483346295238257402922382558500525022863,8316000163838710117506719376,33184319950756111344793029517254289,2967432401262328474184832146917868686909076,2579199332930313723220092981666763788456695495564949,70581019603985004606720223256219,70581019604872646338391249362589,2836696832719398262796318354956207759171231,43080957174540990833166803677486752,2918428407213271075427886747050593991696033,25962752021862809743216383760539298,196734100451948944288804873913742073508,169727697506921907195796180542500003090268138870944626220727,546977864433459540506284932137590457,7879799745257247265131699898,65442650848543003074790019931844,8615847119681118952646287054,2463369306480567638752617739183175442492424250826460,11169735358344089784498317927185855170213503072472467623963143544556,8589250751613829999698681589,8615833542823565050775150344,536331471165347834514038716812336911,64551335232726871148100455603986,123125231877737226027,1327738714250588660870525132465976405838221969384126432808116027,20721134053108227753959041679955852875081281247526362947,1372732979489839657834930415566151677682137155476089624688959303,69907498015659915682935819312972,69235817621356081910089396625232,70580937397031036222988394536788,70580937397474190655024633323350,70580937397621764607614309736284,29856974723800339592255804840255329,7879800040531506121725288290,13364714111732348604591701054101844184423554263557134720867,7879800040531506121725288295,22068044119972070678404813124149101,300739714525800978816940751025774007076557791097,20718713074575373658040483162416586802081787615861907338,1017796322570415821774185911929627829851608266529939339,11727255884768890957004698615693601614076505569718750786526310932379,2814918764644101095832842569276895550447527,20721134342616632616297048859440834884527705322764214184,91513153030457978777406408439290905786993887217146911895163522976423850,22149035090969718413007462299377581,578199712603116866558250497722916782,26937060408415727870973357081534383,169746464599756843485197267249176139211210712058635682422719,35981735964305178072572323040537730850332609,231021370558785811628081622117201190802308296355739231801530620033583539551268759649336393059115003,22068222383337875347116988274515965,21332399439592326927895308135817792478904860889660268543]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2757550927271649009749859596941294354327317387248958191322117653998277247818706711108661847198422264920740164503596784246370521463285005204198430525117031549855743624338544247337043714477379107398475767283543538488095562638554634856405144618233223468379513611050391616984811324240789732743194219941845579007603845214349686520840634822691697640794788733142906268635546557866417122976227962288631457135218191713801382107554892413067583996665348706954815676497535374337752384468018245337325727066175242514923689325073129377906779573014891032511568091807151795078004269198655249182672762320580082595871303531545275712486407992988535932793828547406065411317286222688257364569758092273726862576464522379371146792592016985193477902394016312766167799082905374442349201413904934762354173828457390501896439074601829275927197099856659291916847315733058378172815904477226232679785151834907009106965163439564943918315353963513535715373139248784392505121244311850267551302355404248913485354458028411214051794829556067205466966946625695786426897729817899578898043383459184192241103883751807855457899701500129414162484008500360584193222551470522601863521551717386419376375565401060105558066633806904583391249500811559234625619566080451331884391086729887044040373582184671222923931602815128620293395877789138901761212067686134569730228203091969570228581112965215315334645017377783240983849416745976466308067551402591781521575077467761504793915497132002811433783713345007922521246578906190901907099426436265778141026062991497227031285555448443092848713967880621280484046166025249366139960962321470757250924747617489983879216107419408880727892232341559836862521298781843979064166515333213692196977141674957296087038713811064229787941280538314437887759742082177969650073481758375669296066963925887635295420544864165520329583359784611820100120001987488592839440250346312196996808199628371203995374851378455551054909036174807337820609266624914799875255452450035266062047519625264388113166450776223544351454433084230374121200619384501581469084190900064303996529543658326497523676025646232160260440060526706480183893155326161936055560896964818390117922576526131312331633429927475504300011349113815319754302696449293054768873642900341376754382386387304049182827168252479543096158483202430913508244310430833421092544799997454664710977049183706467299139449848512546501485807114606881383231756044884204743704124023631034329090411321451374845619799245367669376120938448881377994690326221680704592127368563088921171697014432166196511580686209022056932659846544605687730499010750280715943697855480692005395153666703009228964804231329003132935492657673486329696896904976498414018214327086199740141049790388248920734890377038153312169677270558534654071416380920145396572482737746205261765816032543509972110128320407157840657531708581282717773687761128328216368839236380259094562713899527720382846673563674853339506996425562900673656243262182771880139122470823879553627008782961671618533391762164087270622929962333766847958544932754296528070819088761726494970116204096353536570529377531082677321619417)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2595941752738825519874689090051218691430704240566363,70581019603987148333339675500639,234826097466519932616019592346455220183417738895171163102649457332363593446592203402195526171599009,1631358829650352800327723979126577397204865651989127409,766338759793916995195297696270913834044454679795048692,237829829235783712419387591399819386611849908529020910097285942876817404333804783863850747130126583,1923695390498705663205919124721099572713657207436141462886678014362887851297569229154829476111098945784,34401264547526950503678560564977918,212686783988069742070301535284535664895,8262800935296569551089836305,362235157135993127840170233060392804666,346276468837817170751503705438990213435,24015393121575798863379501210181948,29856974733472189069246165207654717,40891873363220322565869724802785598,1393956766192807839581550984337067227783487,1393962083348150193603015755314243567001920,1377628529735974857917716623284116271833409,126764632968600559938,3347538578714851589891679166788,26773998929514030035090420015407430,2836714115766487605114740989320873648431432,3005540701177430095905482099562093550936394,1017796328190263517451947144930920323470850181652652364,960859507292541320435064824582874571039708229999108432,27585225975720745908779091045032274,1948301961099540172139623148747320415124274450669739286017071980591274412034681916205478866209218863443,15960490212941203139484946788503608819854461046660558403930309767687047664606159636706265004800762513039702,15810042085681387849402418048750771962157337970776998339170467063855657383832409462002049979674843775344988,2572472061417531556272183163706237687222085336776899355550510192086205717976948341514381045346231382388916035054926405981,1948301961132144187591764913913488356189786581923148478998611183634105547488312390237438426714346725730,1948301961099540172139623148747320415124274450669739286017071964255726308670099170142954765896848089456,1948301961099540172139623148747320415124274450767830985676799620400334147033667854387597905397698109813,24097523005871627073192303036211579,40242836246231619959664590447878525,130748331344378506447191583072908163360732103687438066773848970987483118102965924691152092088239480315836473732,158171509998065220338330271788184799573993515085527258263498681401338128503394354096018121045976733847350163427740144761989218262472833737099,15960489939534862541608456241940830430151790377715246764884957095013544239071830281288598705368188365939093,129097012336764125953041101688427911777634812833051814471845481608730278287376573775829092092657378753572348310,1855890617977457918334884930556889204250077087924904262227331185564342259338985770092864687224897249691,121280769051555316674725090244750916009051588206342933829651593568394609564273097006160097909605469165017211301,2464390502335373828571912067832142566528269647192490,1948523903600280495897717326398235298243294620343571588547798453446524819386034486512016024716561195437,10293784026563776084854245540022962447088904909409268573831729083238827787476063752573834766565986914873221553,244591987919657471765626453490220310962,1948520132248170198040853097688035342627842274943399302582751515701186008279331155068544890424126448052,130748331340003537632300433097183232083797682219459687027298558024745207181683599786438990177577274851528384952,1071096018254192041020272933139611472143037084580867463688239328144070639371079507861639809538031553738628021723596,1948514124784631670481246361689486781205735383953373284605843300932321240593048451600444356969923453394,1948301961099540172139623148747320415124274450669739290036335304056002233038710666726874217156943389142,130748344783394039226184665133767049086185579967213718454358272376775389927698864989053431730592458408930157017,130748331342190988699573210702198894981748188676751103428245635256275888950082097733408461906333608788726227421,249905248999732955276561551584101409247,15606609996096808537429812754187526918851216928016686909315243892673497997707420725635309594651080599380448,15308265717127938877461593952516053613839679379074053327884823490741319745941910327323298300532361231704545,15606609996063421517777690527233587094018187219957053339348807718043884302072703115104703669516642918965730,15960489665327433093152218009153577635492372614898001356608414730673052727803324129691824938143887778750947,1020286657173300662498371487968687790911656438572310302600754433462460518050206254004829438907935438661754187522532,8774410164361773819293228592250026142503085723286961314441151639072066615462617272774857222330274820012794694730883563,1071090367073602241484068324076925447800813526133184691038444496601421759535764745842439377650497560252425183535599,2967432401262328458466435182585465026748913,237855728123123983213042768760923674409487299174429952941508305620930665074017626588956021785469430,95279699800247085394265982967358246022019049325958178601312592800760073190478006522029900436097082819506750681142687920625219284677966275071]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8240809912834603251648207321801678717493056184256688472182507921184605305485327941247505511054083552849817800498152410984650212554119330257477635498842914969555383554480966928222431411615319399132966759385086226712072332503515698044318925000960405050807304223218474982126868547197689886153361325149083008896363812146893654605627029048674134995349985268114613461891249384806525861578906932252905000324770220803090396222696802285891448150589600899152083046799258313197553954596647695910837699336250142526688240809152653045906110535997987044513724461941313746712147162541524315967151711062732751073348496669098839970402924670850862968381000765743564805731291397787772791327356818354553369151011601448331147369793997464653897790734485393763530387218815886434179558399058777454861780211958444404667076610982811934582836393763999389308504851831199558445280021141346424776134852684069378834540702367632950166938417869260114140138150221172626956228570721611982731191123753135043215297562734709613900619336637546059625677034375033491924409025680938069668331851389690015126802425502183540188056187930410659493016767006718763124897133003230833239741749512271500358692996938228322530479198700535970731309009416290193193597305901785640541748519348906583105476083633801103584499160721207710162178684599521467486661938976137908727048678243986603373741100513207252426804294287552684999693849674175055811240338964176683117690941679318367351238902749795184573729041633478365507538309266971712034646302223030844967722303992827593434167284645768730897918004756628740429099220783968965324821883104205522729393220202578747029897327279771529736077756246603774605137782367494862686417589342796316156176032793189758172935231479237298315430669728693073878915023736437142611660493639793353686773345705306234753766719627852507974415725507886953415778009823724892286707363278788808243421301221426348935810903501492133075049039590221348392834722997086563205849173927872954168192145197567854616321587174951662733420629811623066820560755877319483852939371870015542354136153455170963407981401887105981617418997475569332928731629226277597702733231384136078913645286173171392515118880710445622162103132671294499622291841998200034878145629809425802696135110231194262080105938741536354298181600815133582148332715328783104343884224567487802736591001651094500828430372473850433243860842396523303918885675908332568309320954336008868480328856310583068404327097267216599246221600790177652824705082591083734969508255108250206042329260916442700138012617580771091430706725193010053012282400602205468816405769673508753319389334020923948611512818321452880136723913671986419939773558799844601357183186304335276016084283532961093469755868012791549044996041252594625520129244947281896388322761983927932011826469320822869100346011444682367841786111229161623378825430858214833903235664840145170430746000620605519180465450874125742599673852269327809146574996104674800470901696612469209883225717661444988472104223908343762835400565804943928838167712852547849890374177206625270319279567831040981798588899434968019320211690793325827892780175088156547823938696840645233549204373863485014792266114536557414025017411359731805674509444488770294776633611538923940)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [8774371986013095712499057840236039556988158282260616605079332324851645181506205802745278773297110196210794773545591359,71879661469590935464471473618843292620513977874398481800181758044923186184849986512988792910496868334937776958009375826561,42188055779377568791871748106625667,39516272623949871548131595085635827426927894436170968533169299974138329953084405925942313934785985056451046007192935802209255318200987,71879966835890527862070176291433471694721552174221170517701684816640930615320427565802294291483689587194726530119381394081,130748344783394039169146663149928619097384789927254836303236956441827580214452051479176969018225005569043964582,1071090330323869965017975641497431415108223031375300357641212315997744631873298125103059402249564979780635823547114,130748485887312762996004046820255089274571653405203584383993995547858765838048865294572618082819297382741680875,8774372287066980924953692651241654071105675067167757209122326891422636685769811260719638080387671998606652357916861181,9099362896123369002117922191050107821067608869,4823762012738549894612334668802380632830090561189809642961386918207580976677842469259540708258128733694875952117125590502644753293,29573046788404563085274962620732097907006399456058800558272546618592985546674116688410979059982743902597151390378741198703033578784052141827421770677198819986319800329373727982331470810,11944449268353414668543776962884632913422555050324078875673330018464125572290812650365005493383417665047668981861188012380550460623611309432301742795933197311]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 19886789711460704939645525794055480545856858634251914968908521807442124062222948551546440586071526972593031641799773724605372867271475042361218144819072147980536339653476485233636393659477481388417475980967795258008683126419360614551372629387355015879795908845394881503455745834846882686874350490291573356880522828747277051237216892459840802183738939883469009474974808430864381471195068998010679893297193961760347564828704740149171314243839989267012250217017389039564739093054550568787900588788702639483764520135163397919195926182274054473176241488914870771824265420165908315051519045029212531169623992467222390461974425993369008605304750386165416098308099111975391016124991846288998851945540811059182904386132003971776981247430816245915265910141498353836688969983962549464793512003368664231290708277567271785161289388409510103823267669490634998079802453739575080896958938331820498029455870528574019206977399845320517195095722560164295190598480911827677226283106586148298062842263886125409867258682577020283065742468743208482596559431788575389434019482181034895189565871787663300645863870207802291212021403305021372385469660147331191104234499853837455537403016081525116782456863096416739269737248899626294516698373370518512999881677054403094387727527174701321896651636427266232995809156217165287259513075545149657668140710592688750607677355776920259547097172703063238464498455173705282271526381111303783625904152801699292351876865840801298483437564099054241312334641045673918065417191438274213943755996506846006443602285609586976590820908349830775710463693819473188447307466260603578116449633162795673838642311239759679898607324064490046134831310738553487624748105814464982699129376710492815868169358654143181802006686707484096754234636308991621205448746836876629161814453156379913153483852361026182370241721873857441586864090553678528101183079439080248492910224413808620022789854557075440849398050609763928335549816732442868884619556066253540644022376099852780506969948367646063475022043679599272969092146242095465510742884111382573560699171729199775283858925412642699014694300484232207251839007709294373735388605604589129902520893583155429566886829312592275333125205985899133980148863414501454854156213333248814350897260354123732544114165359421796565465267163593400727661603295680773098031613284052806352858067270938175820549547138547688352360823845552990573345753266558190019933406403719854017417950085076664022381476761998549341825364717617315111900274774286330974424414904068290581519822186599306971819836017581688834314253706869818078337302630984454012071663353688028564218684042150393657740255239051527880835219693889231313275088175153066620262396984334364903229710241642022934897946364674970749538481117484214699849054109800331895566412992449226864271232819298404583002389075744483253497379228766120690005054976368839780)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [130748331338362331874654558900535696103992436555305647897952162779750114136333894765719823883336457436065277158,1071090330370908979872873144611289331804145604359827049923622269068246146177295782598854351661363177277210709042579,1071090330355226938221146096198216700161739024566258588727995830089012895415114804234909067140161785625466338649520,130748485887312062031542791440054361538014500372479133861269841891797588262891269690369969760289317441811621306,70972175395191204490558276800407597156287566721043470952731019494967326129089981978245722930753632380621712622281786762685,3598844560630106775248955859520440161707339798630415175524944289958899748484832285098869379810528736298822676194811501879960843540273655158269675422078380471827254237870970128934358,242261831652003757245938717660767710272469574768553369690051523386588779711549922025196139348520018918977139159201439270642314537065563285470008267264278740814273139311068729589518500472315,40973002991962784874911141545289215]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1069828845062955080396057870721333345833699104923532487018111854207705509807183055211832496116381040287976264544601059043037802545858547619861520147871061461438785887729978209607687763775889334040237853258526925665809788091081056283855938367933749670936918013774748560528579784927925138215885629166591190155589283348063624413595942920723405488200192971925174755769427926031620259290878738967914258045453596936429584242266259653390411887640423159294884525293572315459650120841552078146827794926093842732140050905441034133044899203968590684472875609726361911047838509296463303482710722369163337436294843921569350339200511106461185280278140484076730725599626292354304379986437469978627625148927375896399179890416000654039751187372903692697042843307496039928401891784516690642989208196785423220545492785292103670680269934674652671520348564842191836543603212808990799465500397822832108573570830987677994553585143129996042553357647202242866545967756593461955885549388045940230487776160725812429826556560519971339908750042996036595619860265515582699286676210221523286090507002701895279000405617210013408015213355316730538870025956807904149045404577049255248208513138792326401077674783363349786328138717023118361328740977340785095957270645744215142591706478735358504583561281213294727467728297035069406686703163531500296799395686715175432952562109945021838960048563923037981476094776442922074129582793791772762193838192730958934680718802567168432251621808757933879750493642114782971765018898290166857808162867534309657249251716114965429742593677188924778197059647964303527430332987287655692301725494374343639468462780974631649132414492488149592055873060496877597009863460220519266206786070953753274784803482160268888949255781441218292798647968117039608087991534004305608818665597014129324035338663582404483166525100264103378834129610286208994463870797866539888883882748249840776146056928797263443714179291784719795786269603285509184370220615603973191408985885693132636476964250548757982221119203850759653863710980898563248300035746731443379840877896885650053407138406585353720910025211520741332229308883373432017896250956009596088272605113423267455509775972172606216221104950571061075143773769415258975410662491180655810169466285421931878463161253811777539888221883827119135606761624802534747981863706206973884031008087886675202495539729228433471420501716160263693383062287615203431856958506382603042350059833187571541871957958597930217933246259887495648500714249721662273226326086881471590601830375393136055975570136531199290990685400608065267502523733132055454704597333104583424949308906494205980352860587849224862067990646165407328094408296464089118917480109511561281901823109764599190331469916656744866935321385219203837951385335266363323603973866760)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8377999072300504816789942299183950749928545955979761882265085513847654750046776346759806387856976]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 81 s11 9728 (Replay.Compact.unpack 81 9728 514797738042181931639665789269696124833201259498968846347470946693252752716085081395418101722312721727536301783151704117092411318874202315708125782190030974900629084532872060382641761238477101935697338719879914375302018318199614195044826187594254378081811777398156041100072341639698125477038110061896799450611818384811970038872094057017067710051349179132554572684914042770787169555790135405440984515418911608953257)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203496749385265859338144397062978178827965761501383361160 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))) 9808
  rw [show get s12 9808 = 3618503004345730155203496749385265859338144397062978178827965761501383361160 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203496749385265859338144397062978178827965761501383361160)
    (b1 : f 1 = true)
    (b3 : f 3 = true)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b16 : f 16 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b28 : f 28 = false)
    (b31 : f 31 = false)
    (b32 : f 32 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b70 : f 70 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b80 : f 80 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203496749385265859338144397062978178827965761501383361160 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203496749385265859338144397062978178827965761501383361160 : Nat).testBit z.val → z.val=3 ∨ z.val=7 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=32 ∨ z.val=45 ∨ z.val=53 ∨ z.val=56 ∨ z.val=62 ∨ z.val=65 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=140 ∨ z.val=153 ∨ z.val=155 ∨ z.val=161 ∨ z.val=173 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b3,b4,b12,b13,b16,b22,b26,b28,b31,b32,b49,b51,b61,b65,b70,b76,b77,b80,b86,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have b16 : plus l z d 16 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j8.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b31 : plus l z d 31 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 31 = true ↔ (∃ i,(z i).2.val=30 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 30 0) = true ↔ _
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
    exact eq.mpr (j11.mpr trivial)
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
  have b70 : plus l z d 70 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 70 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 5 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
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
  have b80 : plus l z d 80 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 80 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j7.mpr trivial)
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
  have b102 : plus l z d 102 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 102 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j5.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b3 b4 b12 b13 b16 b22 b26 b28 b31 b32 b49 b51 b61 b65 b70 b76 b77 b80 b86 b90 b102 b113 b125
