import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 69823350956087)) (.fork (leaf 56515293) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 4440571) (leaf 136905775325399)) (leaf 414648984323))) (.fork (.fork (.fork (leaf 4260119) (leaf 112707257376845)) (leaf 43085619283)) (.fork (.fork (leaf 47994573) (leaf 871577492225609516479488327712)) (leaf 18143082831881)))) (.fork (.fork (.fork (.fork (leaf 681) (leaf 95119231787051)) (leaf 58022805)) (.fork (.fork (leaf 4506083) (leaf 698225385127853240133640929290)) (leaf 463107498759))) (.fork (.fork (.fork (leaf 4407687) (leaf 131403384971311)) (leaf 51407077454)) (.fork (.fork (leaf 53582199) (leaf 1084509830362490931463398277174)) (leaf 62128917192777))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,(incC false 20 40 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩,(monoC true 29 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 70927023611969)) (leaf 57236277)) (.fork (.fork (leaf 4473333) (leaf 139105066262651)) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4292891) (leaf 120407060602907)) (leaf 48185458718)) (.fork (.fork (leaf 50436087) (leaf 990414901474535384244131266576)) (leaf 53332287348821)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 100615582834823)) (leaf 38521659407)) (.fork (.fork (leaf 4555257) (leaf 822024830477183337389646970892)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4424109) (leaf 134702322573365)) (leaf 388607566527)) (.fork (.fork (leaf 55073325) (leaf 1158785629363652716748094996564)) (leaf 66527500755017))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩,(monoC true 25 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 19 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,(incC false 3 6 2 (by decide +kernel))⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 70925010280481)) (leaf 56875785)) (.fork (.fork (leaf 4465183) (leaf 138005018599635)) (leaf 441898509007))) (.fork (.fork (.fork (leaf 4260223) (leaf 114912858317003)) (leaf 45636067449)) (.fork (.fork (leaf 49289067) (leaf 931005867666333557036501631032)) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 97318390276241)) (leaf 58384705)) (.fork (.fork (leaf 4522457) (leaf 757673105447744466510940487698)) (leaf 467537224469))) (.fork (.fork (.fork (leaf 4407767) (leaf 132506789159081)) (leaf 52883652708)) (.fork (.fork (leaf 54680061) (leaf 1134023806189564056888371396682)) (leaf 65427854778423))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)) (by decide +kernel))⟩,(monoC true 23 6 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,(endC h 31 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 76425118900227)) (leaf 57629541)) (.fork (.fork (leaf 4489713) (leaf 140204713140347)) (leaf 455858856691))) (.fork (.fork (.fork (leaf 4334095) (leaf 125906229502117)) (leaf 50064736314)) (.fork (.fork (leaf 51714195) (leaf 1049843277800703140339202981928)) (leaf 56630687899719)))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 105015105904687)) (leaf 41743278143)) (.fork (.fork (leaf 5021876) (leaf 841863304062557165278745624596)) (leaf 475457037097))) (.fork (.fork (.fork (leaf 4440477) (leaf 136903761928345)) (leaf 400957104865)) (.fork (.fork (leaf 55990941) (leaf 1193447346517305449837751713954)) (leaf 68725987057741))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩,(monoC true 27 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 26 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(incC false 11 23 6 (by decide +kernel))⟩,⟨⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 69826975162455)) (.fork (leaf 56695539) (leaf 2631743855013002399413158475791326184317681676))) (.fork (.fork (leaf 4456873) (leaf 138004481728683)) (leaf 425253479199))) (.fork (.fork (.fork (leaf 4260183) (leaf 113812943986823)) (leaf 43756789853)) (.fork (.fork (leaf 48731943) (leaf 911196409186092210183895384112)) (leaf 35738356211759)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 96211495673899)) (leaf 58219437)) (.fork (.fork (leaf 4522419) (leaf 742796666782183246296282071052)) (leaf 464852542219))) (.fork (.fork (.fork (leaf 4407735) (leaf 132503030833321)) (leaf 52212482138)) (.fork (.fork (leaf 54335955) (leaf 1129071441200555326253214793800)) (leaf 62129454243913))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (leavePort h 21 (sub (by decide)) [21, 24, 18, 30, 6, 54, 85, 88, 82, 94, 70, 118] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC false 27 54 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩,(monoC true 30 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 70927023824991)) (leaf 57432909)) (.fork (.fork (leaf 4489645) (leaf 140204444672183)) (leaf 454113813233))) (.fork (.fork (.fork (leaf 4301323) (leaf 122609976598727)) (leaf 48856629288)) (.fork (.fork (leaf 50993211) (leaf 1010224360840220446634527490072)) (leaf 56628003282983)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 101716973658265)) (leaf 40132468775)) (.fork (.fork (leaf 4972718) (leaf 836910939368709852820780105746)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4424153) (leaf 134705544192197)) (leaf 396258910933)) (.fork (.fork (leaf 55794309) (leaf 1163737994057491022557568221270)) (leaf 67626072629275))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,(monoC true 26 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 22 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(incC false 8 17 4 (by decide +kernel))⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 70926620958809)) (leaf 57056031)) (.fork (.fork (leaf 4473289) (leaf 139104127393965)) (leaf 445120127705))) (.fork (.fork (.fork (leaf 4276553) (leaf 119309428072601)) (leaf 47111585806)) (.fork (.fork (leaf 50042823) (leaf 940910596906454227163330347068)) (leaf 53331750395921)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 99513654517813)) (leaf 58384737)) (.fork (.fork (leaf 4538825) (leaf 792339658304644129070137081888)) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4407803) (leaf 132507191861423)) (leaf 53823291506)) (.fork (.fork (leaf 54876693) (leaf 1153833264669796396540917596242)) (leaf 66524279136309))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)) (by decide +kernel))⟩,(monoC true 24 6 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide)) (by decide +kernel))⟩,(carry (missingC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 17 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,(endC h 47 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 89619258433539)) (leaf 57826173)) (.fork (.fork (leaf 4506029) (leaf 141304358985975)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4358445) (leaf 128108474212521)) (leaf 50601672770)) (.fork (.fork (leaf 52631811) (leaf 1064700371882249584611597336622)) (leaf 61029808201775)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 107211444477955)) (leaf 42682916941)) (.fork (.fork (leaf 47421063) (leaf 846815668756404478836625522710)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4440531) (leaf 136905372803241)) (leaf 408474215157)) (.fork (.fork (leaf 56187573) (leaf 1238016210762704572061983604852)) (leaf 68727329169461))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,(monoC true 28 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,(carry (bothC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,(incC false 16 33 7 (by decide +kernel))⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 69826438291503)) (.fork (leaf 56548065) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4456849) (leaf 137997233119323)) (leaf 417736368909))) (.fork (.fork (.fork (leaf 4260143) (leaf 112711552966797)) (leaf 43354087511)) (.fork (.fork (leaf 48174819) (leaf 901291679798411096616602468428)) (leaf 35737953542185)))) (.fork (.fork (.fork (.fork (leaf 6425) (leaf 96210421899279)) (leaf 58186665)) (.fork (.fork (leaf 4522393) (leaf 732911281978543932467369525284)) (leaf 464584073995))) (.fork (.fork (.fork (leaf 4407727) (leaf 131404458746027)) (leaf 51809779796)) (.fork (.fork (leaf 53762445) (leaf 1124119076801887445821395845190)) (leaf 62128917192783))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,(incC false 22 45 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h false),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 70927023743073)) (leaf 57269049)) (.fork (.fork (leaf 4489629) (leaf 139105067229307)) (leaf 452637237995))) (.fork (.fork (.fork (leaf 4292929) (leaf 121509793800269)) (leaf 48588161060)) (.fork (.fork (leaf 50812965) (leaf 1010214688548219814063071363096)) (leaf 53332555800661)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 100617059377319)) (leaf 39058595863)) (.fork (.fork (leaf 4563499) (leaf 827006209980988204657079271438)) (leaf 473577759523))) (.fork (.fork (.fork (leaf 4424141) (leaf 134704738771141)) (leaf 390218375877)) (.fork (.fork (leaf 55433817) (leaf 1163737993836125587323841855574)) (leaf 66528305913909))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel))⟩,(monoC true 25 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩,(carry (missingC h 17 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 21 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩,(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)) (by decide +kernel))⟩,(incC false 4 9 3 (by decide +kernel))⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 70926084087873)) (leaf 56908557)) (.fork (.fork (leaf 4473257) (leaf 138005287166179)) (leaf 443509318355))) (.fork (.fork (.fork (leaf 4268551) (leaf 118207768879239)) (leaf 46843117578)) (.fork (.fork (leaf 49665945) (leaf 931005867666333557036501762136)) (leaf 48934106603603)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 97318524526761)) (leaf 58384725)) (.fork (.fork (leaf 4538777) (leaf 792339655980340863884071403552)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4407779) (leaf 132506789388489)) (leaf 53554823278)) (.fork (.fork (leaf 54712833) (leaf 1138976170883411369896294056012)) (leaf 65427989127267))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,(monoC true 23 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩,(endC h 41 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 83022725570691)) (leaf 57662313)) (.fork (.fork (leaf 4497955) (leaf 141304358985919)) (leaf 457335431929))) (.fork (.fork (.fork (leaf 4342093) (leaf 125908377247941)) (leaf 50333204542)) (.fork (.fork (leaf 52271319) (leaf 1054795642494563965795006758954)) (leaf 57731273482279)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 106114751766673)) (leaf 42414448713)) (.fork (.fork (leaf 5218911) (leaf 846815668756404478286534066198)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4440501) (leaf 136904835899561)) (leaf 405521064685)) (.fork (.fork (leaf 56154801) (leaf 1228109365533442170262822191216)) (leaf 68726792233005))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩,(monoC true 27 10 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 29 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC false 14 29 7 (by decide +kernel))⟩,⟨⟨(monoC true 19 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 69827243532351)) (leaf 56728311)) (.fork (.fork (leaf 4456953) (leaf 138004616012003)) (leaf 437334549187))) (.fork (.fork (.fork (leaf 4260193) (leaf 114912724066449)) (leaf 45099130993)) (.fork (.fork (leaf 49108821) (leaf 921101138278652443468940214356)) (leaf 40133315338245)))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 96218744217647)) (leaf 58384681)) (.fork (.fork (leaf 4522451) (leaf 747768376060085868192602570766)) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4407755) (leaf 132505178579145)) (leaf 52480950366)) (.fork (.fork (leaf 54516201) (leaf 1129071441495734758279226654792)) (leaf 62129856897071))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩,(monoC true 22 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩,(endC h 19 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 46 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 72019286728707)) (leaf 57465681)) (.fork (.fork (leaf 4489675) (leaf 140204578791547)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 4309323) (leaf 124801751244899)) (leaf 49393565744)) (.fork (.fork (leaf 51353703) (leaf 1020129090227928585098253926428)) (leaf 56628540203047)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 102814874558491)) (leaf 40669405231)) (.fork (.fork (leaf 5014111) (leaf 841863303177095435342177665044)) (leaf 475188568873))) (.fork (.fork (.fork (leaf 4424189) (leaf 135804250415303)) (leaf 397869720279)) (.fork (.fork (leaf 55827081) (leaf 1183538385630951721292142985310)) (leaf 67626206978075))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,(monoC true 26 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 23 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 24 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(incC false 9 18 5 (by decide +kernel))⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 70926889590881)) (leaf 57088803)) (.fork (.fork (leaf 4473301) (leaf 139104664461493)) (leaf 448073278175))) (.fork (.fork (.fork (leaf 4276565) (leaf 119311441666201)) (leaf 47380054034)) (.fork (.fork (leaf 50239455) (leaf 950815326183454880137596371008)) (leaf 53331750412365)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 99517413531813)) (leaf 58399683)) (.fork (.fork (leaf 4555177) (leaf 817101480593356629586108497930)) (leaf 470893077275))) (.fork (.fork (.fork (leaf 4424093) (leaf 133606435217507)) (leaf 54494462076)) (.fork (.fork (leaf 55040553) (leaf 1158778375661147563935220793428)) (leaf 66526963769429))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 24 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 92919001325703)) (leaf 57990033)) (.fork (.fork (leaf 4506057) (leaf 673482905652448238364382052364)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 4358523) (leaf 130303738617901)) (leaf 51004375112)) (.fork (.fork (leaf 53188935) (leaf 1074605100974805312646807699506)) (leaf 62127843418129)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 109411541508227)) (leaf 42817151055)) (.fork (.fork (leaf 47814327) (leaf 851768033450220264447797690392)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4440547) (leaf 136905641205941)) (leaf 411561599739)) (.fork (.fork (leaf 56351433) (leaf 1247920940039696207939779362936)) (leaf 68727732084845))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,(monoC true 29 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(incC false 18 36 8 (by decide +kernel))⟩,⟨⟨(monoC true 20 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 69825498701911)) (.fork (leaf 56531679) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 4440573) (leaf 137997098901595)) (leaf 414783218435))) (.fork (.fork (.fork (leaf 4260137) (leaf 112707257475149)) (leaf 43219853397)) (.fork (.fork (leaf 48158433) (leaf 871577492225609516479488393248)) (leaf 22541129293829)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 96210421866511)) (leaf 58039191)) (.fork (.fork (leaf 4506085) (leaf 713101823203226734181224775704)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4407723) (leaf 131403384971407)) (leaf 51675545682)) (.fork (.fork (leaf 53746059) (leaf 1109271653573455062324326170688)) (leaf 62128917192781))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC false 20 40 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩,(monoC true 29 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (missingC h 40 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 70927023743041)) (leaf 57252663)) (.fork (.fork (leaf 4489617) (leaf 139105067163771)) (leaf 452503003883))) (.fork (.fork (.fork (leaf 4292909) (leaf 121506840682651)) (leaf 48453926946)) (.fork (.fork (leaf 50796579) (leaf 990414902064898750246514917392)) (leaf 53332555767885)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 100616656707719)) (leaf 38655893521)) (.fork (.fork (leaf 4555261) (leaf 826977195171021643198180671502)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4424117) (leaf 134702591025205)) (leaf 390084141765)) (.fork (.fork (leaf 55417431) (leaf 1163730740281207899548793618518)) (leaf 66528037642343))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,(monoC true 25 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 21 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 7] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,(incC false 4 9 2 (by decide +kernel))⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 70925010329633)) (leaf 56892171)) (.fork (.fork (leaf 4473241) (leaf 138005152948451)) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4260225) (leaf 117111747322053)) (leaf 46173003905)) (.fork (.fork (leaf 49305453) (leaf 931005867666333557036501762104)) (leaf 44531361898505)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 97318524526737)) (leaf 58384717)) (.fork (.fork (leaf 4530727) (leaf 762606125262424593148619816980)) (leaf 467671458581))) (.fork (.fork (.fork (leaf 4407775) (leaf 132506789388457)) (leaf 53286355050)) (.fork (.fork (leaf 54696447) (leaf 1138976170883397857448144502860)) (leaf 65427854876711))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 64, 16] (by decide)) (by decide +kernel))⟩,(monoC true 23 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 80823165411331)) (leaf 57645927)) (.fork (.fork (leaf 4489725) (leaf 141303956299993)) (leaf 457201197817))) (.fork (.fork (.fork (leaf 4342043) (leaf 125907840344261)) (leaf 50198970428)) (.fork (.fork (leaf 52091073) (leaf 1049843277800734667185862017064)) (leaf 56631493189671)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 106113677893785)) (leaf 42280214599)) (.fork (.fork (leaf 5218380) (leaf 841863304062557166928214392852)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4440493) (leaf 136903762026649)) (leaf 405386830573)) (.fork (.fork (leaf 56007327) (leaf 1198399711211152762293703704676)) (leaf 68725987057749))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,(carry (missingC h 29 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 28 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,(incC false 14 29 6 (by decide +kernel))⟩,⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 69827109511271)) (leaf 56711925)) (.fork (.fork (leaf 4456905) (leaf 138004481728715)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4260185) (leaf 114912724033613)) (leaf 44562194537)) (.fork (.fork (leaf 48748329) (leaf 911196409186092210184163819568)) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 96218610196615)) (leaf 58383297)) (.fork (.fork (leaf 4522421) (leaf 747768376060022817247728025614)) (leaf 466060649233))) (.fork (.fork (.fork (leaf 4407751) (leaf 132505178579089)) (leaf 52346716252)) (.fork (.fork (leaf 54499815) (leaf 1129071441495703231432567619656)) (leaf 62129722466349))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩,(monoC true 22 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 72018749857795)) (leaf 57449295)) (.fork (.fork (leaf 4489665) (leaf 140204577906811)) (leaf 454248047345))) (.fork (.fork (.fork (leaf 4309291) (leaf 124801482793059)) (leaf 49259331630)) (.fork (.fork (leaf 51173457) (leaf 1010224360840251973481186525208)) (leaf 56628540153895)))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 101717107974297)) (leaf 40266702889)) (.fork (.fork (leaf 5014110) (leaf 836910939368709853920291733522)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4424165) (leaf 134705812644067)) (leaf 397735486167)) (.fork (.fork (leaf 55810695) (leaf 1168690358751333830316596461656)) (leaf 67626072694811))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩,(monoC true 26 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 23 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,(incC false 9 18 4 (by decide +kernel))⟩,⟨⟨(monoC true 17 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 70926889394241)) (leaf 57072417)) (.fork (.fork (leaf 4473299) (leaf 139104664330421)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 4276563) (leaf 119311307448473)) (leaf 47245819920)) (.fork (.fork (leaf 50059209) (leaf 945862961526514563876414799934)) (leaf 53331750395977)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 99516339658901)) (leaf 58384761)) (.fork (.fork (leaf 4538829) (leaf 812149115899509319876720771140)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4424089) (leaf 133606032564323)) (leaf 54225993848)) (.fork (.fork (leaf 54893079) (leaf 1153833264669805403740172337234)) (leaf 66524816023605))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩,(monoC true 24 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 17 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩,(endC h 59 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 91819355463811)) (leaf 57842559)) (.fork (.fork (leaf 4506033) (leaf 653673446877058986333161201670)) (leaf 461630923525))) (.fork (.fork (.fork (leaf 4358453) (leaf 129207986053219)) (leaf 50735906884)) (.fork (.fork (leaf 53002939) (leaf 1069652736576092392370625183792)) (leaf 61029808365607)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 109411004637315)) (leaf 42686259806)) (.fork (.fork (leaf 47797941) (leaf 846815668756404478836625522758)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4440533) (leaf 136905641074869)) (leaf 408608449269)) (.fork (.fork (leaf 56335047) (leaf 1242968575345848894931856703606)) (leaf 68727597867061))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,(monoC true 28 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 23 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 33 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 88 [87, 84, 96, 72, 120, 24] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(monoC false 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,(incC false 16 33 8 (by decide +kernel))⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 69826572574823)) (.fork (leaf 56564451) (leaf 1267728283084202655529647472768))) (.fork (.fork (leaf 4456857) (leaf 137997233135739)) (leaf 419212944143))) (.fork (.fork (.fork (leaf 4260175) (leaf 113809185431687)) (leaf 43488321625)) (.fork (.fork (leaf 48551697) (leaf 911196408632676376074215096368)) (leaf 35737953558581)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 96211495673871)) (leaf 58203051)) (.fork (.fork (leaf 4522397) (leaf 737863646672391243276268879882)) (leaf 464718308107))) (.fork (.fork (.fork (leaf 4407731) (leaf 132503030833297)) (leaf 51944013910)) (.fork (.fork (leaf 54319569) (leaf 1129066605497276867736515969096)) (leaf 62129454243881))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC false 23 46 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩,(monoC true 30 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 70927023808609)) (leaf 57285435)) (.fork (.fork (leaf 4489643) (leaf 140203907735727)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4292941) (leaf 121510330736797)) (leaf 48722395174)) (.fork (.fork (leaf 50976825) (leaf 1010224359954776731096469012504)) (leaf 53332690001999)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 101716972740661)) (leaf 39729766433)) (.fork (.fork (leaf 4972590) (leaf 827006209981051255601953816590)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4424149) (leaf 134705544077493)) (leaf 396124676821)) (.fork (.fork (leaf 55450203) (leaf 1163737994057486516208356474966)) (leaf 66528440279127))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,(monoC true 25 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (missingC h 18 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 22 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(incC false 8 17 3 (by decide +kernel))⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 70926620958785)) (leaf 56924943)) (.fork (.fork (leaf 4473269) (leaf 139103053652125)) (leaf 443643552467))) (.fork (.fork (.fork (leaf 4276531) (leaf 118210990497927)) (leaf 46977351692)) (.fork (.fork (leaf 49682331) (leaf 935920755438411884356153589818)) (leaf 53330676293649)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 99513654485043)) (leaf 58384727)) (.fork (.fork (leaf 4538781) (leaf 792339658304644127970357018656)) (leaf 470490374939))) (.fork (.fork (.fork (leaf 4407799) (leaf 132507057627309)) (leaf 53689057392)) (.fork (.fork (leaf 54860307) (leaf 1138976170883411369896697168012)) (leaf 66524279119913))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,(monoC true 23 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (missingC h 5 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,(endC h 42 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 88521223381137)) (leaf 57809787)) (.fork (.fork (leaf 4506025) (leaf 141304358985951)) (leaf 460154348287))) (.fork (.fork (.fork (leaf 4342101) (leaf 127008827564131)) (leaf 50467438656)) (.fork (.fork (leaf 52451565) (leaf 1059748007188411278803332268172)) (leaf 57731273482311)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 106114751766697)) (leaf 42548682827)) (.fork (.fork (leaf 47235773) (leaf 846815668756404478836625424406)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4440525) (leaf 136904835899593)) (leaf 406997639919)) (.fork (.fork (leaf 56171187) (leaf 1228113899115955198964373258352)) (leaf 68727060930605))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩,(monoC true 28 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 30 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(incC false 2 5 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(incC false 15 30 7 (by decide +kernel))⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 70922862583841)) (leaf 56744697)) (.fork (.fork (leaf 4456961) (leaf 138005018599603)) (leaf 437468783299))) (.fork (.fork (.fork (leaf 4260209) (leaf 114912858317001)) (leaf 45501833335)) (.fork (.fork (leaf 49125207) (leaf 931005867408065628105368862776)) (leaf 40134925950981)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 97318390243373)) (leaf 58384685)) (.fork (.fork (leaf 4522453) (leaf 747768376060085868192602603558)) (leaf 466329117457))) (.fork (.fork (.fork (leaf 4407763) (leaf 132505178595533)) (leaf 52615184480)) (.fork (.fork (leaf 54532587) (leaf 1129071441495734758279360872520)) (leaf 62129856897103))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)) (by decide +kernel))⟩,(monoC true 22 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 12 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 72020360470531)) (leaf 57613155)) (.fork (.fork (leaf 4489677) (leaf 140204578857083)) (leaf 455724622579))) (.fork (.fork (.fork (leaf 4325659) (leaf 124802288115811)) (leaf 49796268086)) (.fork (.fork (leaf 51533949) (leaf 1049828770395719859609753681960)) (leaf 56630151028807)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 103915996946589)) (leaf 41206341687)) (.fork (.fork (leaf 5021748) (leaf 841863304062539150880236142612)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4432411) (leaf 136901614280857)) (leaf 400822870753)) (.fork (.fork (leaf 55974555) (leaf 1183547452611514839355532492894)) (leaf 67626341195803))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩,(monoC true 27 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 25 10 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(incC false 11 23 5 (by decide +kernel))⟩,⟨⟨(monoC true 18 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 70926889607261)) (leaf 57105189)) (.fork (.fork (leaf 4473315) (leaf 139104933028021)) (leaf 451026428647))) (.fork (.fork (.fork (leaf 4276597) (leaf 119311441764505)) (leaf 47514288148)) (.fork (.fork (leaf 50419701) (leaf 965653078595662189055595044870)) (leaf 53332287332425)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 99517815234611)) (leaf 38118957065)) (.fork (.fork (leaf 4555181) (leaf 817101480593356630685620125706)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4424105) (leaf 134702322065461)) (leaf 54628696190)) (.fork (.fork (leaf 55056939) (leaf 1158785629363639204299945443412)) (leaf 66527500754985))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩,(monoC true 24 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel))⟩,(carry (missingC h 9 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 19 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 95115071037483)) (leaf 58006419)) (.fork (.fork (leaf 4506061) (leaf 688339998553290462583100424198)) (leaf 461899391749))) (.fork (.fork (.fork (leaf 4366867) (leaf 130307497500845)) (leaf 51138609226)) (.fork (.fork (leaf 53565813) (leaf 1079557465668652625655670014100)) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 112706183635021)) (leaf 42951385169)) (.fork (.fork (leaf 47978187) (leaf 871577491081897872010833952800)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4440549) (leaf 136905775308983)) (leaf 411695833851)) (.fork (.fork (leaf 56367819) (leaf 1247920940039705221736103870584)) (leaf 69823350956079))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel))⟩,(incC true 20 41 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC false 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel))⟩,(incC false 18 36 9 (by decide +kernel))⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 69823350956087)) (.fork (leaf 56515293) (leaf 1247920940039705221737177612408))) (.fork (.fork (leaf 4440571) (leaf 136905775325399)) (leaf 414648984323))) (.fork (.fork (.fork (leaf 4260119) (leaf 112707257376845)) (leaf 43085619283)) (.fork (.fork (leaf 47994573) (leaf 871577492225609516479488327712)) (leaf 18143082831881)))) (.fork (.fork (.fork (.fork (leaf 681) (leaf 95119231787051)) (leaf 58022805)) (.fork (.fork (leaf 4506083) (leaf 698225385127853240133640929290)) (leaf 463107498759))) (.fork (.fork (.fork (leaf 4407687) (leaf 131403384971311)) (leaf 51407077454)) (.fork (.fork (leaf 53582199) (leaf 1084509830362490931463398277174)) (leaf 62128917192777))))) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 70927023611969)) (leaf 57236277)) (.fork (.fork (leaf 4473333) (leaf 139105066262651)) (leaf 451160662759))) (.fork (.fork (.fork (leaf 4292891) (leaf 120407060602907)) (leaf 48185458718)) (.fork (.fork (leaf 50436087) (leaf 990414901474535384244131266576)) (leaf 53332287348821)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 100615582834823)) (leaf 38521659407)) (.fork (.fork (leaf 4555257) (leaf 822024830477183337389646970892)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4424109) (leaf 134702322573365)) (leaf 388607566527)) (.fork (.fork (leaf 55073325) (leaf 1158785629363652716748094996564)) (leaf 66527500755017)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 70925010280481)) (leaf 56875785)) (.fork (.fork (leaf 4465183) (leaf 138005018599635)) (leaf 441898509007))) (.fork (.fork (.fork (leaf 4260223) (leaf 114912858317003)) (leaf 45636067449)) (.fork (.fork (leaf 49289067) (leaf 931005867666333557036501631032)) (leaf 43433863553039)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 97318390276241)) (leaf 58384705)) (.fork (.fork (leaf 4522457) (leaf 757673105447744466510940487698)) (leaf 467537224469))) (.fork (.fork (.fork (leaf 4407767) (leaf 132506789159081)) (leaf 52883652708)) (.fork (.fork (leaf 54680061) (leaf 1134023806189564056888371396682)) (leaf 65427854778423))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 76425118900227)) (leaf 57629541)) (.fork (.fork (leaf 4489713) (leaf 140204713140347)) (leaf 455858856691))) (.fork (.fork (.fork (leaf 4334095) (leaf 125906229502117)) (leaf 50064736314)) (.fork (.fork (leaf 51714195) (leaf 1049843277800703140339202981928)) (leaf 56630687899719)))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 105015105904687)) (leaf 41743278143)) (.fork (.fork (leaf 5021876) (leaf 841863304062557165278745624596)) (leaf 475457037097))) (.fork (.fork (.fork (leaf 4440477) (leaf 136903761928345)) (leaf 400957104865)) (.fork (.fork (leaf 55990941) (leaf 1193447346517305449837751713954)) (leaf 68725987057741))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 69826975162455)) (.fork (leaf 56695539) (leaf 2631743855013002399413158475791326184317681676))) (.fork (.fork (leaf 4456873) (leaf 138004481728683)) (leaf 425253479199))) (.fork (.fork (.fork (leaf 4260183) (leaf 113812943986823)) (leaf 43756789853)) (.fork (.fork (leaf 48731943) (leaf 911196409186092210183895384112)) (leaf 35738356211759)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 96211495673899)) (leaf 58219437)) (.fork (.fork (leaf 4522419) (leaf 742796666782183246296282071052)) (leaf 464852542219))) (.fork (.fork (.fork (leaf 4407735) (leaf 132503030833321)) (leaf 52212482138)) (.fork (.fork (leaf 54335955) (leaf 1129071441200555326253214793800)) (leaf 62129454243913))))) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 70927023824991)) (leaf 57432909)) (.fork (.fork (leaf 4489645) (leaf 140204444672183)) (leaf 454113813233))) (.fork (.fork (.fork (leaf 4301323) (leaf 122609976598727)) (leaf 48856629288)) (.fork (.fork (leaf 50993211) (leaf 1010224360840220446634527490072)) (leaf 56628003282983)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 101716973658265)) (leaf 40132468775)) (.fork (.fork (leaf 4972718) (leaf 836910939368709852820780105746)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4424153) (leaf 134705544192197)) (leaf 396258910933)) (.fork (.fork (leaf 55794309) (leaf 1163737994057491022557568221270)) (leaf 67626072629275)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 70926620958809)) (leaf 57056031)) (.fork (.fork (leaf 4473289) (leaf 139104127393965)) (leaf 445120127705))) (.fork (.fork (.fork (leaf 4276553) (leaf 119309428072601)) (leaf 47111585806)) (.fork (.fork (leaf 50042823) (leaf 940910596906454227163330347068)) (leaf 53331750395921)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 99513654517813)) (leaf 58384737)) (.fork (.fork (leaf 4538825) (leaf 792339658304644129070137081888)) (leaf 470624609051))) (.fork (.fork (.fork (leaf 4407803) (leaf 132507191861423)) (leaf 53823291506)) (.fork (.fork (leaf 54876693) (leaf 1153833264669796396540917596242)) (leaf 66524279136309))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 89619258433539)) (leaf 57826173)) (.fork (.fork (leaf 4506029) (leaf 141304358985975)) (leaf 460288582399))) (.fork (.fork (.fork (leaf 4358445) (leaf 128108474212521)) (leaf 50601672770)) (.fork (.fork (leaf 52631811) (leaf 1064700371882249584611597336622)) (leaf 61029808201775)))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 107211444477955)) (leaf 42682916941)) (.fork (.fork (leaf 47421063) (leaf 846815668756404478836625522710)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4440531) (leaf 136905372803241)) (leaf 408474215157)) (.fork (.fork (leaf 56187573) (leaf 1238016210762704572061983604852)) (leaf 68727329169461)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 69826438291503)) (.fork (leaf 56548065) (leaf 1257824460501553204927940493436))) (.fork (.fork (leaf 4456849) (leaf 137997233119323)) (leaf 417736368909))) (.fork (.fork (.fork (leaf 4260143) (leaf 112711552966797)) (leaf 43354087511)) (.fork (.fork (leaf 48174819) (leaf 901291679798411096616602468428)) (leaf 35737953542185)))) (.fork (.fork (.fork (.fork (leaf 6425) (leaf 96210421899279)) (leaf 58186665)) (.fork (.fork (leaf 4522393) (leaf 732911281978543932467369525284)) (leaf 464584073995))) (.fork (.fork (.fork (leaf 4407727) (leaf 131404458746027)) (leaf 51809779796)) (.fork (.fork (leaf 53762445) (leaf 1124119076801887445821395845190)) (leaf 62128917192783))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 70927023743073)) (leaf 57269049)) (.fork (.fork (leaf 4489629) (leaf 139105067229307)) (leaf 452637237995))) (.fork (.fork (.fork (leaf 4292929) (leaf 121509793800269)) (leaf 48588161060)) (.fork (.fork (leaf 50812965) (leaf 1010214688548219814063071363096)) (leaf 53332555800661)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 100617059377319)) (leaf 39058595863)) (.fork (.fork (leaf 4563499) (leaf 827006209980988204657079271438)) (leaf 473577759523))) (.fork (.fork (.fork (leaf 4424141) (leaf 134704738771141)) (leaf 390218375877)) (.fork (.fork (leaf 55433817) (leaf 1163737993836125587323841855574)) (leaf 66528305913909)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 70926084087873)) (leaf 56908557)) (.fork (.fork (leaf 4473257) (leaf 138005287166179)) (leaf 443509318355))) (.fork (.fork (.fork (leaf 4268551) (leaf 118207768879239)) (leaf 46843117578)) (.fork (.fork (leaf 49665945) (leaf 931005867666333557036501762136)) (leaf 48934106603603)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 97318524526761)) (leaf 58384725)) (.fork (.fork (leaf 4538777) (leaf 792339655980340863884071403552)) (leaf 467805692693))) (.fork (.fork (.fork (leaf 4407779) (leaf 132506789388489)) (leaf 53554823278)) (.fork (.fork (leaf 54712833) (leaf 1138976170883411369896294056012)) (leaf 65427989127267))))) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 83022725570691)) (leaf 57662313)) (.fork (.fork (leaf 4497955) (leaf 141304358985919)) (leaf 457335431929))) (.fork (.fork (.fork (leaf 4342093) (leaf 125908377247941)) (leaf 50333204542)) (.fork (.fork (leaf 52271319) (leaf 1054795642494563965795006758954)) (leaf 57731273482279)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 106114751766673)) (leaf 42414448713)) (.fork (.fork (leaf 5218911) (leaf 846815668756404478286534066198)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4440501) (leaf 136904835899561)) (leaf 405521064685)) (.fork (.fork (leaf 56154801) (leaf 1228109365533442170262822191216)) (leaf 68726792233005))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 69827243532351)) (leaf 56728311)) (.fork (.fork (leaf 4456953) (leaf 138004616012003)) (leaf 437334549187))) (.fork (.fork (.fork (leaf 4260193) (leaf 114912724066449)) (leaf 45099130993)) (.fork (.fork (leaf 49108821) (leaf 921101138278652443468940214356)) (leaf 40133315338245)))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 96218744217647)) (leaf 58384681)) (.fork (.fork (leaf 4522451) (leaf 747768376060085868192602570766)) (leaf 466194883345))) (.fork (.fork (.fork (leaf 4407755) (leaf 132505178579145)) (leaf 52480950366)) (.fork (.fork (leaf 54516201) (leaf 1129071441495734758279226654792)) (leaf 62129856897071))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 72019286728707)) (leaf 57465681)) (.fork (.fork (leaf 4489675) (leaf 140204578791547)) (leaf 455590388467))) (.fork (.fork (.fork (leaf 4309323) (leaf 124801751244899)) (leaf 49393565744)) (.fork (.fork (leaf 51353703) (leaf 1020129090227928585098253926428)) (leaf 56628540203047)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 102814874558491)) (leaf 40669405231)) (.fork (.fork (leaf 5014111) (leaf 841863303177095435342177665044)) (leaf 475188568873))) (.fork (.fork (.fork (leaf 4424189) (leaf 135804250415303)) (leaf 397869720279)) (.fork (.fork (leaf 55827081) (leaf 1183538385630951721292142985310)) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 70926889590881)) (leaf 57088803)) (.fork (.fork (leaf 4473301) (leaf 139104664461493)) (leaf 448073278175))) (.fork (.fork (.fork (leaf 4276565) (leaf 119311441666201)) (leaf 47380054034)) (.fork (.fork (leaf 50239455) (leaf 950815326183454880137596371008)) (leaf 53331750412365)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 99517413531813)) (leaf 58399683)) (.fork (.fork (leaf 4555177) (leaf 817101480593356629586108497930)) (leaf 470893077275))) (.fork (.fork (.fork (leaf 4424093) (leaf 133606435217507)) (leaf 54494462076)) (.fork (.fork (leaf 55040553) (leaf 1158778375661147563935220793428)) (leaf 66526963769429))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 92919001325703)) (leaf 57990033)) (.fork (.fork (leaf 4506057) (leaf 673482905652448238364382052364)) (leaf 461765157637))) (.fork (.fork (.fork (leaf 4358523) (leaf 130303738617901)) (leaf 51004375112)) (.fork (.fork (leaf 53188935) (leaf 1074605100974805312646807699506)) (leaf 62127843418129)))) (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 109411541508227)) (leaf 42817151055)) (.fork (.fork (leaf 47814327) (leaf 851768033450220264447797690392)) (leaf 7147429601283))) (.fork (.fork (.fork (leaf 4440547) (leaf 136905641205941)) (leaf 411561599739)) (.fork (.fork (leaf 56351433) (leaf 1247920940039696207939779362936)) (leaf 68727732084845))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 69825498701911)) (.fork (leaf 56531679) (leaf 1252872095844639916863203786938))) (.fork (.fork (leaf 4440573) (leaf 137997098901595)) (leaf 414783218435))) (.fork (.fork (.fork (leaf 4260137) (leaf 112707257475149)) (leaf 43219853397)) (.fork (.fork (leaf 48158433) (leaf 871577492225609516479488393248)) (leaf 22541129293829)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 96210421866511)) (leaf 58039191)) (.fork (.fork (leaf 4506085) (leaf 713101823203226734181224775704)) (leaf 463241732871))) (.fork (.fork (.fork (leaf 4407723) (leaf 131403384971407)) (leaf 51675545682)) (.fork (.fork (leaf 53746059) (leaf 1109271653573455062324326170688)) (leaf 62128917192781))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 70927023743041)) (leaf 57252663)) (.fork (.fork (leaf 4489617) (leaf 139105067163771)) (leaf 452503003883))) (.fork (.fork (.fork (leaf 4292909) (leaf 121506840682651)) (leaf 48453926946)) (.fork (.fork (leaf 50796579) (leaf 990414902064898750246514917392)) (leaf 53332555767885)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 100616656707719)) (leaf 38655893521)) (.fork (.fork (leaf 4555261) (leaf 826977195171021643198180671502)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4424117) (leaf 134702591025205)) (leaf 390084141765)) (.fork (.fork (leaf 55417431) (leaf 1163730740281207899548793618518)) (leaf 66528037642343)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 70925010329633)) (leaf 56892171)) (.fork (.fork (leaf 4473241) (leaf 138005152948451)) (leaf 442032743119))) (.fork (.fork (.fork (leaf 4260225) (leaf 117111747322053)) (leaf 46173003905)) (.fork (.fork (leaf 49305453) (leaf 931005867666333557036501762104)) (leaf 44531361898505)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 97318524526737)) (leaf 58384717)) (.fork (.fork (leaf 4530727) (leaf 762606125262424593148619816980)) (leaf 467671458581))) (.fork (.fork (.fork (leaf 4407775) (leaf 132506789388457)) (leaf 53286355050)) (.fork (.fork (leaf 54696447) (leaf 1138976170883397857448144502860)) (leaf 65427854876711))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 80823165411331)) (leaf 57645927)) (.fork (.fork (leaf 4489725) (leaf 141303956299993)) (leaf 457201197817))) (.fork (.fork (.fork (leaf 4342043) (leaf 125907840344261)) (leaf 50198970428)) (.fork (.fork (leaf 52091073) (leaf 1049843277800734667185862017064)) (leaf 56631493189671)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 106113677893785)) (leaf 42280214599)) (.fork (.fork (leaf 5218380) (leaf 841863304062557166928214392852)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4440493) (leaf 136903762026649)) (leaf 405386830573)) (.fork (.fork (leaf 56007327) (leaf 1198399711211152762293703704676)) (leaf 68725987057749))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 69827109511271)) (leaf 56711925)) (.fork (.fork (leaf 4456905) (leaf 138004481728715)) (leaf 435857973953))) (.fork (.fork (.fork (leaf 4260185) (leaf 114912724033613)) (leaf 44562194537)) (.fork (.fork (leaf 48748329) (leaf 911196409186092210184163819568)) (leaf 37933755179011)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 96218610196615)) (leaf 58383297)) (.fork (.fork (leaf 4522421) (leaf 747768376060022817247728025614)) (leaf 466060649233))) (.fork (.fork (.fork (leaf 4407751) (leaf 132505178579089)) (leaf 52346716252)) (.fork (.fork (leaf 54499815) (leaf 1129071441495703231432567619656)) (leaf 62129722466349))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 72018749857795)) (leaf 57449295)) (.fork (.fork (leaf 4489665) (leaf 140204577906811)) (leaf 454248047345))) (.fork (.fork (.fork (leaf 4309291) (leaf 124801482793059)) (leaf 49259331630)) (.fork (.fork (leaf 51173457) (leaf 1010224360840251973481186525208)) (leaf 56628540153895)))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 101717107974297)) (leaf 40266702889)) (.fork (.fork (leaf 5014110) (leaf 836910939368709853920291733522)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4424165) (leaf 134705812644067)) (leaf 397735486167)) (.fork (.fork (leaf 55810695) (leaf 1168690358751333830316596461656)) (leaf 67626072694811)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 70926889394241)) (leaf 57072417)) (.fork (.fork (leaf 4473299) (leaf 139104664330421)) (leaf 445254361817))) (.fork (.fork (.fork (leaf 4276563) (leaf 119311307448473)) (leaf 47245819920)) (.fork (.fork (leaf 50059209) (leaf 945862961526514563876414799934)) (leaf 53331750395977)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 99516339658901)) (leaf 58384761)) (.fork (.fork (leaf 4538829) (leaf 812149115899509319876720771140)) (leaf 470758843163))) (.fork (.fork (.fork (leaf 4424089) (leaf 133606032564323)) (leaf 54225993848)) (.fork (.fork (leaf 54893079) (leaf 1153833264669805403740172337234)) (leaf 66524816023605))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 91819355463811)) (leaf 57842559)) (.fork (.fork (leaf 4506033) (leaf 653673446877058986333161201670)) (leaf 461630923525))) (.fork (.fork (.fork (leaf 4358453) (leaf 129207986053219)) (leaf 50735906884)) (.fork (.fork (leaf 53002939) (leaf 1069652736576092392370625183792)) (leaf 61029808365607)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 109411004637315)) (leaf 42686259806)) (.fork (.fork (leaf 47797941) (leaf 846815668756404478836625522758)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4440533) (leaf 136905641074869)) (leaf 408608449269)) (.fork (.fork (leaf 56335047) (leaf 1242968575345848894931856703606)) (leaf 68727597867061)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 69826572574823)) (.fork (leaf 56564451) (leaf 1267728283084202655529647472768))) (.fork (.fork (leaf 4456857) (leaf 137997233135739)) (leaf 419212944143))) (.fork (.fork (.fork (leaf 4260175) (leaf 113809185431687)) (leaf 43488321625)) (.fork (.fork (leaf 48551697) (leaf 911196408632676376074215096368)) (leaf 35737953558581)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 96211495673871)) (leaf 58203051)) (.fork (.fork (leaf 4522397) (leaf 737863646672391243276268879882)) (leaf 464718308107))) (.fork (.fork (.fork (leaf 4407731) (leaf 132503030833297)) (leaf 51944013910)) (.fork (.fork (leaf 54319569) (leaf 1129066605497276867736515969096)) (leaf 62129454243881))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 70927023808609)) (leaf 57285435)) (.fork (.fork (leaf 4489643) (leaf 140203907735727)) (leaf 452771472107))) (.fork (.fork (.fork (leaf 4292941) (leaf 121510330736797)) (leaf 48722395174)) (.fork (.fork (leaf 50976825) (leaf 1010224359954776731096469012504)) (leaf 53332690001999)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 101716972740661)) (leaf 39729766433)) (.fork (.fork (leaf 4972590) (leaf 827006209981051255601953816590)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4424149) (leaf 134705544077493)) (leaf 396124676821)) (.fork (.fork (leaf 55450203) (leaf 1163737994057486516208356474966)) (leaf 66528440279127)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 70926620958785)) (leaf 56924943)) (.fork (.fork (leaf 4473269) (leaf 139103053652125)) (leaf 443643552467))) (.fork (.fork (.fork (leaf 4276531) (leaf 118210990497927)) (leaf 46977351692)) (.fork (.fork (leaf 49682331) (leaf 935920755438411884356153589818)) (leaf 53330676293649)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 99513654485043)) (leaf 58384727)) (.fork (.fork (leaf 4538781) (leaf 792339658304644127970357018656)) (leaf 470490374939))) (.fork (.fork (.fork (leaf 4407799) (leaf 132507057627309)) (leaf 53689057392)) (.fork (.fork (leaf 54860307) (leaf 1138976170883411369896697168012)) (leaf 66524279119913))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 88521223381137)) (leaf 57809787)) (.fork (.fork (leaf 4506025) (leaf 141304358985951)) (leaf 460154348287))) (.fork (.fork (.fork (leaf 4342101) (leaf 127008827564131)) (leaf 50467438656)) (.fork (.fork (leaf 52451565) (leaf 1059748007188411278803332268172)) (leaf 57731273482311)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 106114751766697)) (leaf 42548682827)) (.fork (.fork (leaf 47235773) (leaf 846815668756404478836625424406)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4440525) (leaf 136904835899593)) (leaf 406997639919)) (.fork (.fork (leaf 56171187) (leaf 1228113899115955198964373258352)) (leaf 68727060930605))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 70922862583841)) (leaf 56744697)) (.fork (.fork (leaf 4456961) (leaf 138005018599603)) (leaf 437468783299))) (.fork (.fork (.fork (leaf 4260209) (leaf 114912858317001)) (leaf 45501833335)) (.fork (.fork (leaf 49125207) (leaf 931005867408065628105368862776)) (leaf 40134925950981)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 97318390243373)) (leaf 58384685)) (.fork (.fork (leaf 4522453) (leaf 747768376060085868192602603558)) (leaf 466329117457))) (.fork (.fork (.fork (leaf 4407763) (leaf 132505178595533)) (leaf 52615184480)) (.fork (.fork (leaf 54532587) (leaf 1129071441495734758279360872520)) (leaf 62129856897103))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 72020360470531)) (leaf 57613155)) (.fork (.fork (leaf 4489677) (leaf 140204578857083)) (leaf 455724622579))) (.fork (.fork (.fork (leaf 4325659) (leaf 124802288115811)) (leaf 49796268086)) (.fork (.fork (leaf 51533949) (leaf 1049828770395719859609753681960)) (leaf 56630151028807)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 103915996946589)) (leaf 41206341687)) (.fork (.fork (leaf 5021748) (leaf 841863304062539150880236142612)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4432411) (leaf 136901614280857)) (leaf 400822870753)) (.fork (.fork (leaf 55974555) (leaf 1183547452611514839355532492894)) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 70926889607261)) (leaf 57105189)) (.fork (.fork (leaf 4473315) (leaf 139104933028021)) (leaf 451026428647))) (.fork (.fork (.fork (leaf 4276597) (leaf 119311441764505)) (leaf 47514288148)) (.fork (.fork (leaf 50419701) (leaf 965653078595662189055595044870)) (leaf 53332287332425)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 99517815234611)) (leaf 38118957065)) (.fork (.fork (leaf 4555181) (leaf 817101480593356630685620125706)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4424105) (leaf 134702322065461)) (leaf 54628696190)) (.fork (.fork (leaf 55056939) (leaf 1158785629363639204299945443412)) (leaf 66527500754985))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 95115071037483)) (leaf 58006419)) (.fork (.fork (leaf 4506061) (leaf 688339998553290462583100424198)) (leaf 461899391749))) (.fork (.fork (.fork (leaf 4366867) (leaf 130307497500845)) (leaf 51138609226)) (.fork (.fork (leaf 53565813) (leaf 1079557465668652625655670014100)) (leaf 62127843418185)))) (.fork (.fork (.fork (.fork (leaf 4260113) (leaf 112706183635021)) (leaf 42951385169)) (.fork (.fork (leaf 47978187) (leaf 871577491081897872010833952800)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4440549) (leaf 136905775308983)) (leaf 411695833851)) (.fork (.fork (leaf 56367819) (leaf 1247920940039705221736103870584)) (leaf 69823350956079))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x2c001800d000e0044007842b085a10bc25584ad095e10c4219843908f211b400a8295053a0a8415182a905620ae40dd81bd061a06fc0e18311062a0c640e681d303b2077c19281e5065e07ac0f881f703fa080c10582130436088c12f861702e2116c305861f04660b4c306835906b608541188225041a0d4c102834305a207fc16384bf09b612c40fc849505b207cc1b38335057a12cc312836f05b613bc27e84f70b5217cc083811101fd18960048013008e0974123837706f60b7429882de8c47000400580090026000c00680070022003c215842d085e12ac2578431086610e423c846d0942005414a829d05420a8c15482b1057206ec0de830d037e070c1888315063207340e981d903be0c940f2832f03d607c40fb81fd0406011c12f825d0492185c0b8845b0a0e14141648347042a1834119860f044e087c1aa821705a20d2425f84db096208141a182d903fe0b1c1b481f9092a09041b881f306ee0b6c19a82dd09de147c15e85a9096613dc08385f3022203fa307c0090026001c00884af008e0974309860f04820b641bb852505b91886000800b0012004c001800d000e0044215842d085e12ac2578431086610e423c846d09420a5414e82a105460aa415882b9037606f418681bf03860c4418a8319039a074c0ec81df064a079419781eb03e207dc0fe8203008e097430e86190a0a0b242a0834700960854039860d00c608cc31082d106aa089c309860f04820b641bb852505b91886000800b000600340038011001e10ac216842f095e10c4219843908f212142368015003a010c14a829d05420a8c15482b1057206ec0de830d037e070c1888315063207340e981d903be0c940f2832f03d607c40fb804704be097430b816f02e2116c23784bf09b60b643078369044e090410f8377042e0b741a485170a3a08140ff833d03f20b140f984b503da178419880fb023a079c1958111026a0c9c083812502660c842d6860504ce11cc14982b70ab2155c2008467055e11842d446198002002c0048003001a001c0088005001e10ac216842f06fa0e2c25584ad086210cc21c8479090a11b4250801d052a0a7415082a305520ac415c81bb037a0c340df81c306220c5418c81cd03a607640ef832503ca0cbc0f581f103ee07f4101820b0426086c1118611059e185c0b8845b08de182c119860d042a08341a38205059207fc19e83ed07de0fa40fc82c503e6129c0f683350662079c195832703c2076c0ea81cf06360c5c18981c503820c3c185861f05a60d641ad8361044a0d4c16884bf096212d427386190bc204740a7813502a604940a185ad0be6099c21b847305360adc1c68399057a135416b83cb082a15842c08079012a023230fc001001600240098003001a001c008842b085a10bc25584af086210cc21c847908da0a5414e82a105460aa415882b9037606f418681bf03860c4418a8319039a074c0ec81df064a079419781eb03e207dc0fe82030416084c02385230a5a137425d82dd05be0b64168837b06a60dd4112823f04560d9c118461d8002002c0048013000600340038011085610b421784af086210cc21c847908da128414a829d05420a8c15482b1057206ec0de830d037e070c1888315063207340e981d903be0c940f2832f03d607c40fb81fd0406011c28385210a060b242a0834700960854039860d00c601c4119861d0a5a137416f82d906f60da412382408c3b00040058003001a001c0088005001e10ac216842f095612b42188433087211e4242846d003a0a5414e82a105460aa415882b9037606f418681bf03860c4418a8319039a074c0ec81df064a079419781eb03e207dc30882cf0c2e05bc0b8845b08de0b4c30d8227043e0d5410b82d1069208140ff833d03f20b140f984a7096a139c0f686190bc20cc41fa83f1023a0cac09a81250b5a099c23982b70836155c22c85988c3700240098007002212bc023825d0492090c309835d048208d4123836b06f60b6429782de8c3300040058003001a003c2188479090a1284015861702e2116c25f84b509ce1784073811d01de04d4066812f0baa174c24882770ba1185e0b6816a8c2b09ec0b546118002002c0048013000600340038011085610b421784ad095e10c4219843908f211b42508295053a0a8415182a905620ae40dd81bd061a06fc0e18311062a0c640e681d303b2077c19281e5065e07ac0f881f703fa080c105804704ba0924121834d0c1a08cc308860b0a060b241a3834f043e089c3098241048e0dec16f852f0a5a0b64169836b046a0d72309c007002212b4257823b06d208d416c835d09ba0b4a308c001001600240098003001a001c008842b085a10bc25684af086210cc21c847908da128414a829d05420a8c15482b1057206ec0de830d037e070c1888315063207340e981d903be0c940f2832f03d607c40fb81fd0406011c12e85070a0a0b241a3834f043e089c30782d90a4a137416e82d306ee0d74120823b0469183e0048013000e0044256804704ba0924121836b06d208d4120835d06ee0b4c29182dc8c1b08b41138007002212ac256821d06aa0894168835b09760b4a305c0090026001c00884af008e08e411f860b05ba14c429282df05b20dec1b482470481182e0048013000e0044257804704ba0dd41bb837b04820b7c1b4852f05b1) (q (ReplayFast.packedGroup 6 0x240098003001a001c008842b085a10bc25584af086210cc21c847908da128414a829d05420a8c15482b1057206ec0de830d037e070c1888315063207340e981d903be0c940f2832f03d607c40fb81fd0406011c12e82490486184416786270a0e14141648541068e012c10a80730c1a01b4119860f044e0d5416884db05b20dac1b182d707920f0420385888c43000400580090026000c00680070022003c215842d085e12ac2578431086610e423c848508da128400a8033052a0a7415082a305520ac415c81bb037a0c340df81c306220c5418c81cd03a607640ef832503ca0cbc0f581f103ee07f4101804704be097430882cf0c2e05c422d846f0c4e141c28282c9068e085430682330c1e089c10f8355042e0b441a484db040a0b640ff836903f209040f9837703da0b74198851703ce0c9c0f081db03aa073c18d8317062607140e0830f061618841418613074605cc30a816702d2101430f84ef0c160e3414d84370b5a16ac0788111020d182e000800b0012004c001800d000e0044215842d085e12ac2188433087211e423684a1052a0a7415082a305520ac415c81bb037a0c340df81c306220c5418c81cd03a607640ef832503ca0cbc0f581f103ee07f410186270a0e14141648347042a1834119860f044e087c1aa821705a20d2410281ff03f207cc19a82bd0966182a30fc001001600240098003001a001c0088005001e10ac216842f06fa0dfc1c584ab095a12bc2188433087211e423684a100620a5414e82a105460aa415882b9037606f418681bf03860c4418a8319039a074c0ec81df064a079419781eb03e207dc0fe8203008e09741248611059e185c0b786230c4e14ac2838505059215041a3804b00ea028410a8073012a02a4306805f00ce01ac0378091013608cc307822706aa0b4425f84db05b20da41b882db0816109c1f285950ade0f8c14085850ad6152420184490b35182e000800b0012004c001800d000e0044007842b085a10bc25584af086210cc21c847908da128400a8295053a0a8415182a905620ae40dd81bd061a06fc0e18311062a0c640e681d303b2077c19281e5065e07ac0f881f703fa080c023825f04ba185c0b8845b0c4e141c28282c9068e085430682330c1e089c1aa82d1097e136c25882d906d209041bb82dd0a3a13bc27b85f301fe0444083810b0b5211f42e546138002002c0048013000600340038011001e10ac216842f06fe0e2c25584af086210cc21c847908da128400a8031006a0a5414e82a105460aa415882b9037606f418681bf03860c4418a8319039a074c0ec81df064a079419781eb03e207dc0fe8203008e097c12e82490c220b3c30b816f02e2116c31186270a0e14141648541068e012c050821500e602a43068067013608cc3078227043e0d5410b82d1069212fc26d84b1040a0b640ff833d06d207e4120837103e60ddc19a82dd0a3a184c2b9828107ca15ac16d828508061024277860b057a12cc27b85f301fe0444083810b0b5211f42e5460b8002002c0048013000600340038011001e10ac216842f095612bc2188433087211e4242846d0942005400d8295053a0a8415182a905620ae40dd81bd061a06fc0e18311062a0c640e681d303b2077c19281e5065e07ac0f881f703fa080c023825f04ba185c0b8845b08de188c31385070a0a0b242a0834700ea085404a860d011208cc3078227043e0d5410b82d10692136c10282d903fe0da40fc824103e60ddc0f682dd0662145c0f3832703c2076c0ea81cf06360c5c18981c503820c3c185838d07620a6c2bb843704ca16b42d380f10222041a313c00100160024001800d000e0044215842d085e12ac25684af086210cc21c847908da12840198295053a0a8415182a905620ae40dd81bd061a06fc0e18311062a0c640e681d303b2077c19281e5065e07ac0f881f703fa080c10582130436088c313860b0c3e189411982d30c1a0d641ad821504620894106834706a608141a182c905a207fc19e83ed07de0fac26d81f905b207cc1b38335047e0dbc122861d04aa095c30982830c361862309c00106fe0e2c311856d0589186e311849b093e13cc15e82c705b60ec41f3857a8c3b0024009824b06f20dd416f853105b9189e000800b0012004c001800d000e0044215842d085e12ac2578431086610e423c846d09420a5414e82a105460aa415882b9037606f418681bf03860c4418a8319039a074c0ec81df064a079419781eb03e207dc0fe82030a060b242a0834700960854039860d00ce01bc11986270c3a186c1b4861305b2089c26d835505a1186e000800b0012004c001800d000e0044215842d085e12b42188433087211e42368295053a0a8415182a905620ae40dd81bd061a06fc0e18311062a0c640e681d303b2077c19281e5065e07ac0f881f703fa011c12e82490c220b3c30b816f0c4609041b8824706f60b7c29682d30c36089c10f8217069208141a181ff067a07e416281f30936127c2798335058e0b6c15e83e7083a0fec1f085948c4f00041bf838b00661844167861702de188c14183f307f215ca311c001001600240098003000e0044215842d06fe0e2c2578031006600dc30882cf0c2e05bc143862105060e7c1ee83a1074a188c313850307f2150402580a100e602a4033809b0ae20a042b546278002) (ReplayFast.packedGroup 3 0x100c2ca8591076e0f642bb82650a7d184e000800b0012004c001800d000e0044007842b085a10bc25584af086210cc21c8479090a11b4250801500860a5414e82a105460aa415882b9037606f418681bf03860c4418a8319039a074c0ec81df064a079419781eb03e207dc0fe8203008e097c12e861702e2116c23786270a0e14141648347042a1834119860f044e087c1aa821705a20d2425f84db040a0b640ff836903f209040f9837703da0b7419885170a3a079c19381e103b607540e7831b062e0c4c0e281c1061e0c2c1c6829b086e16b407881570222059408281630c0a0a4c30984c70996168a309c0010016))) (q (ReplayFast.packedGroup 2 0x7640ef832503ca0cbc0f581f103ee07f4101804704ba092430882cf0c2e05bc31186270a0e14141648541068e012c03a821500e60254306806f01020224119860f044e087c1aa821705a20d2426d820506860b640ff833d06d207e41b881f3066a188430982bd093613c424e82c505b60b1c205842707ca) (q (ReplayFast.packedGroup 1 0x340038011085610b421784ab095e10c4219843908f211b4250801b052a0a7415082a305520ac415c81bb037a0c340df81c306220c5418c81cd03a6) (ReplayFast.packedGroup 0 0x2002c00480130006))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x100002000000001006200008000000080000000041401011051000260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100002000000001006200008000000080000000041401011051000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (ReplayFast.packedGroup 5 0xac415c82c5037606f418681bf03860c4418a81c7039607440eb81dd0646078c19681e903de07d419d8203008e097412482430c3205bc0b8845b0c3608943058505059215041a3804b042a01cc308805d04820dc41bb82dd0a4a148c28c860f05b20b4c102836b067a08d40fb835d03e2089c0f583330c1a0d5419782bd05a2079425884b3064a077c0ec81d3039a072418b8313038a0704187830b053610dc30b82db07be0f5c2a2460b8012004c0038011095e011c30d82250c16090430e837b05be14bc29882d905ba0da411986128c3b00240098007002212b4257861b044a187416c852509ba0b74169837506b608fc11c82328c3b00240098007002212b430d8225045608c41b38369047e08cc1ba835b05ba148c169461b8002002c0048013000600340038011001e10ac216842f07060e3c25584ad095e10c4219843908f211b42508295053a0a8415182b105720b140dd81bd061a06fc0e18311062a071c0e581d103ae077419181e3065a07a40f781f50676080c10582130436088c30c816f02e2116c10e8353042a0b441068347097e12ec26d84b1040a0b2416982d9067a140c282835903ee182c11881f106ce07ac199823f06de0cbc15e824503ca12cc19281df03b2074c0e681c9062e0c4c0e281c1061e0c2c14d84370c2e0b6c1ef83d70c1a1514126824b06f20dd416f853105b9183630c817108b60ea41d5860c8c3305b40b54617800e0044255801504be13bc27884fd09ee16ac2f98107022203fa30ac001001600240098003001a10ac216842f086210cc21c847908da128414a829d05420a8c15882b9058a06ec0de830d037e070c1888315038e072c0e881d703ba0c8c0f1832d03d207bc0fa833b0406011c283850305be0b241bd8347048e085412086108c2700240098007002212b4023822b06b608c416983670a5a08fc16f837b06e918460038011095612b4257823b046a184416984dd09760b64168836906aa08cc11682268c23001c00884ab095e0d6c1ae8233044e0da41aa82d909b60b42307c0090026000c0068007002212b425784a1008e097412482430a4a148c16c82d306d60d6c11a823306ba0da41138241043e182c10b850506920b22306c0010016000c006800f085610b42178383071e10c4219843908f212142368015052a0a7415082a305620ae40dd81bd061a06fc0e18311062a071c0e581d103ae077419181e3065a097c0f58333065e0af40f2832503be0c7c0ec82af03a60c742358461039a0aac0e48317062607140e0830f06160a6c21b8453091a168c2d28123026a044a305c0090026011c12e824706ee0dec16e853105bd) (q (ReplayFast.packedGroup 3 0x10c4219843908f211b42508295053a0a8415182b105720b140dd81bd061a06fc0e18311062a071c0e581d103ae077419181e3065a07a40f781f50676080c023825d0492090c30c816f02e2116c30d82250c16140c30a82c90a8214bc296834700960b64169821500e60dac308805d046a0dc41ae8227043e0d5410b82d1069212fc2588205067a07dc0f881eb0666183419782bd03ca12cc19281df03b2074c0e681c9062e0c4c0e281c1061e0c2c14d84370c2e0b6c1ef83d70a89182e000800b0012004c001800d000e0044007842b085a10bc1c1838f095612b42578431086610e423c846d09420a5414e82a10546) (ReplayFast.packedGroup 1 0x2002c0048013000600340038011001e10ac216842f07060e3c25584ad095e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x102000000001006200008000000080001000040401021051000220 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x102000000001006200008000000080001000040401021051000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x80c1a981fd044a07dc1ad81f1046607ac1998239065e0af41b781e505b60c9427781df03b2074c0e681c9062e0c4c0e281c1061e0c2c14d8437091a16ac0838113022204d407a81230b7e113c2d146198002002c0048013000600340038011085610b4217838f095612b42578431086610e423c846d094200dc14a829d05420a8c15882b9037606f418681bf03860c4418a81c7039607440eb81dd0646078c19681e903de07d40fd8201008e097414386190c46187c16c852509b6137416e82d105a60ddc120823b046a0d741138355042a18441648345068e084c101835303fa08940fb835b03e208cc1998239057a0dbc27882da8c230004004801300060dfc1c583ed0a0a0fac30882550ad9187e000800b0012004c001800d000e0044215842d085e0dfc1c5838f095a10c4219843908f211b42508295053a0a8415182b1057206ec0de830d037e070c1888315038e072c0e881d703ba0c8c0f1832d03d207bc0fa81fb0402082410882190442011c12e824904860dac11a861f05a60d5c1ae822f044e0d9410f82170c4a0b241f6850507d615b412a824b0c1e08fc1b6836705b608c42788359057a088c199821b03e2084c0fb820b040607f2312c0010016000c00680070022003c215842d085e0e0c1c784ab086210cc21c8479090a11b4250801500560a5414e82a105460ac415c81bb037a0c340df81c306220c540e381cb03a2075c0ee832303c60cb40f481ef03ea07ec100804704be0974310817108b611bc1a283490426081410d81ff044607e41ac81f30462189416884bf09b612c431383690c3a08cc1bb835b05ba089428b821d042a0d1c10181fd03ee07c40f58333065e0af40f284b3064a077c0ec81d3039a072418b8313038a0704187830b053610dc24685ad01ba03c40a380ef0222054c0668105027e16842eb848704ee1742313c0010016000c006800f085610b42178383071e10c4219843908f212142368015052a0a7415082a305620ae40dd804704be0974124862102de05c422d846f04820dc41bb82db05ba13bc278851f0a2e0af419a832f03ca0c940ef81d903a607340e48317062607140e0830f06160a6c21b85ad01ba03c409280ef022204d40638107022e16942df846108be16f2312c0010016000c006842b085a10bc1c78431086610e423c846d052a0a7415082a305620ae40dd81bd061a06fc0e18311062a071c0e581d103ae077419181e3065a011c12e824906aa0d4c10a8225068e0d6c101823303fa0da40fb837103e20b6c19984f10579187e000800b0012004c001800d000e0044215842d085e12ac2188433087211e423684a1052a0a7415082a305620ae40dd81bd061a06fc0e18311062a071c0e581d103ae077419181e3065a07a40f781f503f608041048211008e097429184bb05ba0b441bb83510482088c3058229044e08bc1aa860d042a187c16446238002002c0038011085a10bc25780410c4205bc0b8829107be0f5c1f285450c2e0eac1e9845f0b1e1544037807300a118860b6816a8c1b0004004801300060dfc1c583ed0a0a0fac30682550ad9187e000800b00060034215842d085e0e3c2188433087211e42368295053a0a8415182b1057206ec0de830d037e070c1888315038e072c0e881d703ba0c8c0f1832d03d207bc0fa81fb04020d141a3821304060d4c0fe822503ee08ac0f8823106660d9c15e836f09e20b6a30ec0010016000c006842b085a10bc1c78431086610e423c846d052a0a7415082a305620ae40dd81bd061a06fc0e18311062a071c0e581d103ae077419181e3065a0d9c1b4836f04660b6c1ad84f1044a0af410e8333042a07c41a381f7040607f230dc0010016000c006842b085a10bc1c78431086610e423c846d052a0a7415082a305620ae40dd81bd061a06fc0e18311062a071c0e581d103ae077419181e3065a011c12e824906ba0d6c1138233043e0da41a78371068e0b6c10184f103fa0af40fb81f106651866000800b0012000c215842d06fe0e2c02e808300e60254025807b0a820fb41f5856c8c2f00040058009000610ac216837f0716154c03080bb00e602fc02580b70a820fb41f585708c2b000400580090026000c006842b085a10bc2188433087211e423684a1052a0a7415082a305620ae40dd81bd061a06fc0e18311062a071c0e581d103ae077419181e3065a07a40f781f503f60804023836906ce08cc11f835b06ea08941bd835305be084c28283450591184e000800b0012004c001800d000e0044215842d085e12ac25b8431086610e423c846d09420a5414e82a105460ac415c81bb037a0c340df81c306220c540e381cb03a2075c0ee832303c60cb40f481ef03ea07ec100804704ba0b442f885230a5a0b741bb837504820dec1b482df046614141ad82c9044a0d141a982128c23000400580090026000c0068007002210ac216842f095610c4219843908f211b414a829d05420a8c15882b9037606f418681bf03860c4418a81c7039607440eb81dd0646078c19681e903de07d40fd820104120844292852f09b60b7416f82d106f20d441b98223047a0d6411b82308c1f0024009824506ea0de416e853105bd18360048013000e004425785230a5a137416e82df05b20de41b283730479182e0038011095a12bc116835d04660b4c1b484dd05b1) (q (ReplayFast.packedGroup 6 0xa8c15882b9037606f418681bf03860c4418a81c7039607440eb81dd0646078c19681e903de07d40fd82010412011c12f862102e2116c101834103fa07dc19b81f103d60ccc19782bd03ca0ca419281df03b2074c18e81cd03920c5c18981c503820c3c185829b086e123430f811101f218741f7850507d6183416f85d906f60dd411f836d06ce0b6c11884ef045616ac11280db02260d4c0778135069603440698123059e16841d08487086a11ec16385ef0bc51876000800b0012000c00680070022003c215842d085e0e0c25684af086210cc21c8479090a11b42508015052a0a7415082a305620ae40dd81bd061a06fc0e18311062a071c0e581d103ae077419181e3065a07a40f781f503f6080412f862102e2116c1648541068a012c0598213069a01cc05f8353059e01b405e82250b2e08ac118836106ce0dbc16d84ef0b56044c09a81230b46168423a84c708a6121c15b82d705560b0421183c7079a0f142c446278002002c0048013000600340038011001e10ac216842f07060e3c25684af086210cc21c8479090a11b42508295053a0a8415182b1057206ec0de830d037e070c1888315038e072c0e881d703ba0c8c0f1832d03d207bc0fa81fb040208241088219044218840b8845b08de0d5c1ae822f044e0d9410f82170c4e187415e8615040607f40fb81f103d60cbc0f2832503be07640e981cd03920c5c18981c503820c3c185829b086e123430f811101e203f408085ad0c26145c25d860f0c06150429580b30b2e02fc05e461f8016003c1c18485002a097c310817108b6041408385a1086a169a30ac0090026000c00680070022003c25584a1008e0974124862102e2082c109821b04460d6411883670c2a0ddc30f82dd0a0a14641648347042a08741aa822505a20d6c258851d04660da41b882db09de189230ac0070022003c255862102e209041b7836905b608cc277835b044a0d4c16884bf096213f4312461d8002002c0048013000600340038011085610b421784ab086210cc21c847908da128414a829d05420a8c15882b9037606f418681bf03860c4418a81c7039607440eb81dd0646078c196833303e207dc0fe82030416084c10d822306b208c430e82c90a0a183c30f85230a5a12ec12082dd0c2a0b4230ec04704ba09243108171068e187410a84ef043a0b6c112837106b60da4119460f8012004c00183ef0a0a0fac307861f04820da4119835b044a087410a820d0c211876000800b00060034007842b085a10bc1c18431086610e423c848508da005414a829d05420a8c15882b90376011c12f825d0c4205c422d846f06920d1c102821503fe08740fc822503e60d6c19a8233065e0da40f28241064a0ddc0ef82dd03b2145c0e981cd03920c5c18981c503820c3c185829b086e16ac2d68107022203c2307c0010012004c001837f07160fb428283eb0ada0954125860e8c4f00040058003001a001c008800f085610b4217838f095610c4219843908f211b414a829d05420a8c15882b9037606f418681bf03860c4418a81c7039607440eb81dd0646078c19681e903de07d40fd8201041208443108171047e0db41b382db046213bc1ac822304360d4410982d1041612fc25884fd0c4a080c15e81fd066607dc0f846118002002c0098003001a001c008800f085610b4217838f095610c4219843908f211b42508015052a0a7415082a305620ae40dd81bd061a06fc0e18311062a071c0e581d103ae077419181e3065a097c310816f02e2116c237861104360d4c11182d106b212fc258823106ce0dbc16d84ef09fa189415e833303e207dc0fe82030686082c1a682cf07420b1c24a85a901b6041c0aa80ef0222059406380cf01a2034c07a81610bb216fc22f85bd09fe17a42f285ff0a6e12a42f746258016001c008838f0956005412f862102e2116c25984f70be603fc0888107021616a423e85ca8c3f0024009804704ba091c1bb837b05ba14c416f46118002002c001800d000e0044215842d085e0e0c1c784b7086210cc21c847908da005414a829d05420a8c15882b9037606f418681bf03860c4418a81c7039607440eb81dd0646078c19681e903de07d40fd82010412097c310817108b6084c1a5820b059e080c1a083a103fa0b1c0fb849503e207ac199832f057a079424b832503be07640e981cd03920c5c18981c503820c3c185829b086e12342d380db028a03bc0a980d5027a17c425985c68c47000400580090026000c0068007002210ac216842f071e12ac2568431086610e423c846d0942005414a829d05420a8c15882b9037606f418681bf03860c4418a81c7039607440eb81dd0646078c19681e903de07d40fd820104120844023825f04ba18840b8845b0a261454292852f09b61374288850f05ba0b44169837706a20904111823b06b208d4118835d046e089c1aa82150c460b24282861105be0dec1ba823f06da08e416d823309de0d6c112835304260d2c10582cf04060d041d081fd058e07dc24a81f10b520ccc06d82bd01de125c06885e48c4700040058003001a0014007842b085a10bc1c1838f086210cc21c8479090a11b400a8295053a0a8415182b1057206ec0de830d037e070c1888315038e072c0e881d703ba0c8c0f1832d03d207bc0fa81fb0402097c310817108b611bc1a283470426) (ReplayFast.packedGroup 5 0x1001600240098003001a001c008842b085a10bc1bf838b095612b42578431086610e423c846d094200dc14a829d05420a8c15882b9037606f418681bf03860c4418a81c7039607440eb81dd0646078c19681e903de07d40fd8201008e097412482430c4205bc30b8623050e1864283850307f20b242a08345009601cc033857307e60b3c1a6821d044a189c16c836b046a186c169852d09760b7c168837b06aa091c11382410c15189e000800b0012004c001800d000e0044215842d085e0dfc1c584ab095a10c4219843908f211b42508037052a0a7415082a305620ae40dd81bd061a06fc0e18311062a071c0e581d103ae077419181e3065a07a40f781f503f60804023862102de188c14386190a0e140c1fc82c90a820d14025807300ce15cc1f982cf069a14bc26d84dd05be0b44169837b06aa091c113824106ba08ec11a46238002002c0048013000600340038011085610b425684af094200e4023862102de185c31185070a060fe416485410096028403980a900ce026c31383f305120b3c30f81f103ee07f41018347069e087c113822d0466187416c852f09ba0b7c169837b06ba091c11a8241047518760048013000e0044256804704ba0924121836b06d208d4120835d048e0b4c1bd852d05bd187e000800b00060034007842b085a10bc1c1838f086210cc21c8479090a11b414a829d05420a8c15882b9037606f418681bf03860c4418a81c7039607440eb81dd0646078c196862102e2116c23781eb06660cbc15e81e5064a077c0ec81d3039a072418b8313038a0704187830b053610dc246861f0b5a044407846278002002c0038011085a0dfc1c584af006215cc2b88281072a15aa30bc001001600240018007002210ac216842f06fe0e2c257862102de05c41ef83d707ca185c22f86270a820fb41f5857100ce01ec039809500a2020c2a883ab0a89189e000800b000e0044216842f095e012c05080730152017404b854507561542311c001001600240098003001a001c008842b085a10bc25584ad095e10c4219843908f211b42508295053a0a8415182b1057206ec0de830d037e070c1888315038e072c0e881d703ba0c8c0f1832d03d207bc0fa81fb04020824108804704ba0924121862305b20dac11a862705a6148c29684bb05ba0b441bb83510482088c1b4860b0452089c117835506ca085430e820b068e084c16483530a0a089416f822b06f608c41ba823f06cd1876000800b0012004c001800d001e10ac216842f07060e3c2188433087211e4242846d0942005414a829d0542)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x100102000000001006200008000000080002000041401021051000220 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100102000000001006200008000000080002000041401021051000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x7640ef832503ca0cbc19a862303e60b740fc850303fe0b241a482048c4b000400580090026000c006800700220014007842b085a10bc1be8383071e12ac2568431086610e423c848508da1284253801d052a0a7415082a305620ae40dd861d02e2116c237811d029e04d40a98125025204ec0a185ad0be6099c21b847305360c2c18781c1038a0c4c18b81c9039a074c0ec81df064a079419781eb03e207dc0fe82030416084c10d822306b208c41b3823f0c460b7428183f5059215041a4804b015e081403980b103fe017c05581f90a9207cc22083350b6e151c15e826d09aa16ea311c00100160e3c23c82b9008e097430e816f06ee0dd4120836f04960da4128823306b6089410e8215069a0834167820503fe07e40f981ed066a0cc415e832b09ee0adc16d8385082e155a306c0090026000c00680070022003c25584af0942011c30e81710a4214c429285190a36183416c823506ba089c10f82170c460b4425a84b10c4a18840f981f903fe08141068349042a0b2410e8505044a0b7c1ad837b0466091c12086128c4b000400580090026000c006800f085610b42178383071e10c4219843908f2121423684a1094e0074018803700860a5414e82a105460ac415c81bb037a0c340df81c306220c540e381cb03a2075c0ee832303c60cb430e817108b611bc2f085df050e126c24f8281057a176c19980cf03e203bc0fb80dd01da07f42d686050406099c21b829304160a6c109830b04360c3c11181c106b20714118831306ce0c5c11f81c9048a07340e981d903be0c940f2832f066a07cc0fc81ff040a08341a4834f05920b3c1f683ef0a0a160c16f825906f1188e000800b0012004c001800d001e10ac216842f071e10c4219843908f2121423684a1094e00740188043052a0a7415082a305620ae40dd81bd061a06fc0e18311062a071c0e581d103ae077419181e3065a07a40f781f503f6080410482110c3a05bc0b8845b08de0d441aa8223042a0d641068231040a0d9c0ff823f03f209140f98617096a12c431085e10bbe126c24f8281057a176c1998335019e07c419780ef03ee0ca406e80ed03fa16b4302820304ce11cc1498347056e0b241c285570a0a09441bc82de8c4300040058003001a001c008800f085610b42178383071e12ac2188433087211e4242846d094e010c14a829d05420a8c15882b9037618740b8845b08de03ec08e814f022204d40a9810f024a04cc0a185ad0c0a17cc21b847305260a6c185830f038207141898317039207340e981d903be0c940f2832f066a0af426a84f70c0d185e000800b000600340038011001e10ac216842f07060e3c25b8431086610e423c848508da129c14a829d05420a8c15882b9037618740b8845b08de17c430c80d501de037407385ad086e126414d85e10616124c18782bd03820cd40e2832f0626079418b83250392077c0e681d903a5187e0048013000e004400784ab095e011c12e82490c3a05bc0b8845b08de05cc13d816702d20ea430f81f103ee07f4101820b0426185c168861b06a6148429282250c1a0b641ad8235046618641b484ef08ce09041b882db048e0f7c125824d0a89185e00380110c3a05c422d84e709b6185a30fc0010016000c006800f085610b42178383071e10c4219843908f2121423684a7002a0a5414e82a105460ac415c81bb037a0c340df81c306220c540e381cb03a2075c0ee832303c60cb412f861d02e2116c23781eb06660cbc15e81e5064a077c0ec81d3039a072418b8313038a0704187830b053610dc24684530b5a168c0788111020918760b6816a8c3700240098003001a001c00884af0942011c12e82490486082c1098353044a0d6c119861b0a5e0b641b58369046a09041ae8377044e0b741aa8503042a0d1c164461b8012004c001800d0942011c30a8241047608d41ae822706aa08541a382c90a061414309837b05bd1866000800b000600340038011001e10ac216842f07060e3c25684b7086210cc21c8479090a11b425084a7002a00c414a829d05420a8c15882b90376097c16985f106ba03540a0822701de054c1aa80db01ba039c0a682150b5a083421b8205053607fc18581f9061e07cc0e081c506260c5c0e481cd03a607640ef832503ca0cbc19a82bd0926126c2ee85a9050212542ed46178002002c001800d001e10c42198479090a1284253802b006212d425f86170bc2177c24f82810bb6033c08d80ef026a039409685d30baa09dc24885d08c2f00040058003001a003c2188479090a1284253802b01ce04740778135019a04bc2e985d504ee12442e846158012004c023825d048e0ddc1bd82dd0a0e0b7a309c0090026001c00884af04720da411f82d906ea149416e46118002002c0048013000600340038011085610b421784ad086210cc21c847908da128414a829d05420a8c15882b9037606f418681bf03860c4418a81c7039607440eb81dd0646078c19681e903de07d40fd820106de0db41b3823104560d6411282d306a6084c1a282c90a061414305460f8002002c001800d000e004400784ab086611e425084a7096a12fc25885f301d6050c0778153019e053c2f085df093e176a306c0090026001c00884af008e0974124824304760dac12082d906ee149416e460b8012004c02385230a5a0b7416f837b06e9) (ReplayFast.packedGroup 5 0x340038011085610b4217837f095612bc2188433087211e42368295053a0a8415182b1057206ec0de830d037e070c1888315038e072c0e881d703ba0c8c0f1832d03d207bc0fa81fb04020824108861d02de05c430f85230a5a137425d861505b20b441a88223045208bc1b2861109f6137c27082db07be0f5c312860d0a06150402580a100e602a402e8061012e15142a983ab0aa11836000800b0012004c001800d000e0044215842d085e12ac2578431086610e423c846d052a0a7415082a305620ae40dd81bd061a06fc0e18311062a071c0e581d103ae077419181e3065a07a40f781f503f6080410482110c3e148c26e84bb05b20b441a88223045208bc1b2823d05ba18341b946258002002c0048013000600340038011085610b421784ab095e10c4219843908f211b42508295053a0a8415182b1057206ec0de830d037e070c1888315038e072c0e881d703ba0c8c0f1832d03d207bc0fa81fb0402187c291852d09ba12ec30a82d905a209041b48233045a089c1aa850508160b242a0834500960d3403982cf00de109c2c9460d8002002c0048013000600340038011085610b421784ab095e10c4219843908f211b414a829d05420a8c15882b9037606f418681bf03860c4418a81c7039607440eb81dd0646078c19681e903de07d40fd82010412187c29684dd09760b6416882df0c160de411f824d04b60d9c2a2823107a608ac2c9858f044a10641a9834b059d187e00980070022003c25584ad095e011c12e8249048618740b7817108b611bc169861f04f205d430686250a26138c27382d905a20dac11a86188c4b00040058013000600340038011001e10ac216842f07060e3c2558431086610e423c848508da129c14a829d05420a8c15882b9037606f418681bf03860c4418a81c7039607440eb81dd0646078c196861d02e2116c237862509b61444168861b040607f40fb81f103d60ccc19782bd03ca124c19285df03be04740ec813503a604940e685ad039210dc18b829b06260c2c0e281c1061d18960038011095612bc023825d0492090c16c836b046a0d74113821f042e1894168861706aa07cc10a81f9041a08140ff46258002002c004801300060034007842b085a10bc1c1838f086210cc21c8479090a11b425084a7003a00c414a829d05420a8c15882b9037606f418681bf03860c4418a81c7039607440eb81dd0646078c196861d02e2116c23784b5097e12c431285e10bbe126c24f8281057a176c3078333019e07c407781f701ba07f42d6820304ce10dc239820b0536084c185821b061e088c0e08359038a08c41898367062e08fc0e481cd03a6)) (q (ReplayFast.packedGroup 4 0x82c167820303fa07dc0f881eb06660cbc15e83290926126c2f0811d026a049409785ad0bae099c239827f099a160415b841505ad1856000800b0012004c001800d000e0044007842b085a10bc1c784ab095a12bc2188433087211e4242846d0942129c00e8295053a0a8415182b1057206ec0de830d037e070c1888315038e072c0e881d703ba0c8c0f1832d03d207bc0fa81fb040218740b7817108b611bc30f850d0a4614b426e84bb0a16185416c82d104820da4119822d044e0d5410a86110c4a0b242a08345068e012c0598213040601cc05f835303fa018c05e822503ee165c11581f106c207ac199832f057a0ca4249849b0bc2047409a8125025e16b42eb826708e6133415b82d7070a108c2ab46258002002c0048013000600340038011001e10ac216842f071e12ac2578431086610e423c848508da1284253801d052a0a7415082a305620ae40dd81bd061a06fc0e18311062a071c0e581d103ae077419181e3065a07a40f781f503f6080430e816f02e2116c237861f0a4614b426e84bb0c2a0b64168824106d208cc116822706aa08543088503059215041a2834700960d341018073059e07f403181f703e207ac199832f057a0ca4249849b0bc2047409a81250b5a099c23982b7070a106c2ab46118002002c00480130006) (q (ReplayFast.packedGroup 2 0xac415c81bb037a0c340df81c306220c540e381cb03a2075c0ee832303c60cb40f481ef03ea07ec1008209042218740b8845b08de187c28685230a5a137425d850b05b20b441a88223045208bc1b2823d0c22189416e83730c2a0fb41f7850505be182c1bc823f04b20d9c118835f045608941a982130696) (ReplayFast.packedGroup 1 0x400580090026000c00680070022003c215842d085e0e3c25584af086210cc21c8479090a11b4253801d005e0a5414e82a10546))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x100202000000001006200008000000080001000041401021051000220 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x100202000000001006200008000000080001000041401021051000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x330505)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x200000000000000000000000000000002000000000000000000000 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000000000000000000002000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x10bc25584ad086210cc21c847908da128414a829d05420a8c15882b905ae06ec0de830d037e070c1888315038e072c0e881d703ba0c8c0f1832d03d207bc0fa81fb0402183428182c9068a084c307836309b6137416882d306a60d6c112460f8012004c0038011095e011c12e824904861834283823b06d6090416c82470a5e0dec16f46158002002c0048013000610ac216861b02de05c430685210a061504025807300c601c420d855708b21662306c001001600240098003001a001c008800f085610b421784ab095a12bc2188433087211e423684a1003a0a5414e82a105460ac415c82d7037606f418681bf03860c4418a81c7039607440eb81dd0646078c19681e903de07d40fd8201008e0974124861b02e2116c234846f08ba18341b186150a0a0b242a08345009601d405080af042601cc04a80a90162086c02f806300ce01a4044809b0156088c3078613044a08741a98215069a0b441a382cf097e12ec26d820306820b4c16c81fd06b207dc1b081f106d207ac1208371065e0ddc0f2832905ba0c9428b81df063e07640e981cd03920c5c18981c503820c3c185861f080610a420682c7092a182c13384730ab20ada30fc00f090a186c0b8845b08de187c31286170b5a03c4088810702121872312c0010016001c0088005001e10ac217837d095a007430d817109060e8c2a484410a8e188430c826708e60adc21083ff0ab11886000800b000e004421684af00620a042b4461d8002002c0038011001e10b41bf838b095e10f40188033006e186c0b7817108b611a4237845d0c2e186430585ab050215a421d8287050616c42b984f507ca0b6a30bc01d04ce10dc239829b056e0e6421085808c3f0004002800f06fa10f4242861b02e211a4237845d02e6187c13d854902d2110422584550b5e16dc084811101e5184e0048013000e004425684af05ae011c12e822b06b60d84169852309ba0b7416c837704820da2307c0090026001c00884ab095a12bc16b804704ba144c16c860f05a20d4c112822b06b60d8416983690a4609041bb82dc8c1f001c00884ad05ae011c12e861b02e212ec28e82d305ba0d641bb836104820da230ac00100160024001800d000e0044007842b085a10bc1bf838b095612b42578431086610e423c846d09420a5414e82a105460ac415c82d7037606f418681bf03860c4418a81c7039607440eb81dd0646078c19681e903de07d40fd82010412084430a835f0c3605bc0b8860f0c260b64120836706d208fc1b78361048a185c16983590446086c1a8821306960b441058345059e12fc1018341059207f419d83ed07de0fac1f481f7066e07c40f58333065e0794194832503be0c7c0ec81d3039a072418b8313038a0704187830b0c3a0b741ba824b049e094c12a825704b2188426f84e70ae20b12310c001000a003c1be843d090a186c0b8846908de117431085490882188c0b9827b02d2112c22a85af0b6e042408880f28c4700040038011001e0df41c584ab087a00bc30d817108ba158413f839d07360b0415e8489096612e42e485f30216044407f46218002002c001800d001e10cc21c843d08da007401b861b02de05c422d846908de117430f84810c4203ac07f814301de04440a980c7020e052c2df845f0b7a11842d485a5050e099c2bf46218002001c008800f06fe0e2c255861b02de05c422e86210c32129c25282c50be615c427a83e505b518860038011001e12ac00e861b02e21174133843708e6160414d82b7082e0e3416d82bd09ea12cc2f9461f8002002c001800d000e0044007842d095612b42198439087a12142368023004e00dc01f861b02de05c422d846908de11742c2817300d609ec039816702d2012422584550b5e037c084813701de04440a980c1018e032407980f5028a16dc2df8471089a117c2de826f08c214fc2d4859f0b820a1c2768273051e15dc163461d8002002c0048013000600340038011001e12ac2198439087a11b430d816f02e2116c234846f08ba145c298851d05be0de412b8619086e0a6c1c682bd096612e42f980eb01fe050c077811102a6031c084814b0b6216fc231845f0b79186e0b6816a8c33003c21e8485003600dc22d846908de16b40788111020e16942d58461092a099414382af058e0f442bc46178012004c02385230a5a0b7416f837b06e91856000800b000600340038011085610b421784ab095a10c4219843908f211b414a829d05420a8c15882b9037606f418681bf03860c4418a81c7039607440eb81dd0646078c19681e903de07d40fd82010412084410c822104520d5c11182d306a212ec16846138012004c023825d048e0ddc1bd82dd0a620b7a308c001001600240098003000a10ac216837d0a060fd42a08549009601cc02f460f8002002c0048013000600340038011085610b421784ab095a10c4219843908f211b414a829d05420a8c15882b905ae06ec0de830d037e070c1888315038e072c0e881d703ba0c8c0f1832d03d207bc0fa81fb0402082410880470a4a14bc26d84dd05ba0b7c16882d306f60d441ba8223047e0d6411c83608c1b00240098007002212bc023825d0492090c11d836b04820b641bb852505b9182e00980070022003c257843d090a011c12e85a5020e044407880f50b5a16fc28b850f05ba0b641bb824106d1) (ReplayFast.packedGroup 5 0x2c0048013000600340038011085610b4217837f071612ac25684af086210cc21c847908da128414a829d05420a8c15882b905ae06ec0de830d037e070c1888315038e072c0e881d703ba0c8c0f1832d03d207bc0fa81fb0402011c12e82490c3605bc0b8860d0a060b242a083450096084c039821b00ce088c30982d90c1e089410e8353042a0d341688347059e12ec10182d306760d641b0836906e2137c27e84e705b60b141ee83f30ae51846000800b0012004c001800d085610b42178431086610e423c846d09420a5414e82a105460ac415c81bb037a0c340df81c306220c540e381cb03a2075c0ee832303c60cb40f481ef03ea07ec100861b0c1a140c16483450c1e089410e834d059e188c13d817307e21842311c001001600240098003001a001c0088005001e10ac216842f06fa0dfc25584ad095e10c4219843908f210f4242846d0942008c14a829d05420a8c15882b905ae06ec0de830d037e070c1888315038e072c0e881d703ba0c8c0f1832d03d207bc0fa81fb0402011c12e82490c3605bc0b8845b08d211bc22e860d0a0e140c1648541068a012c10980730436017c03082230c260b643078225043a0d4c10a82d1068e12fc25d820305a607f41ac81f706c207c41b481eb04820dc4197824706520dec16f816702d2112c22a85af01be042409b80ef0222054c06380c901e603d40a285b70b7e11c4220845f0a9216f41fe826f08c2154c2e085a50a5211cc16d83db056d1846000800b0012004c001800d000e0044002800f085610b421784ab095a10c4219843908f210f4242846d094200ac14a829d05420a8c15882b9037606f418681bf03860c4418a81c7039607440eb81dd0646078c19681e903de07d40fd82010c3605c422d846908de11743068503059215041a2804b015e084c03980b100ca02b43078225043a0d4c10a834d05a20d1c16784bf04060d040fe81f7066e07c40f58333065e0794194832503be07640e981cd03920c5c18981c503820c3c185861107ea110431182770abe0e9c16384950c3e1694083811101e616dc23b8451056e0a6c1cb86148c3f000400580090026000c006842b085a10bc2188433087211e423684a1003a0a5414e82a105460ac415c81bb037a0c340df81c306220c540e381cb03a2075c0ee832303c60cb40f481ef03ea07ec100860d0a060b241a2860f044a087410a834d068e0b3c10181fd03ee07c40f5832f0652099c2398615056d183e0048013000e004425684af05ae011c30685070c1e0d8c30982d904560d6c1b082d306d214b412082df06f6091a309c001001600240098003001a001c008842b085a)) (q (ReplayFast.packedGroup 3 0x77419181e3065a07a40f781f503f6080430d816f0c1a140c1648541068a012c05080730152019c04d860f044a08741a682cf0c26188c13d817307e2184414183f90ae215cc14083a10ad51846000800b0012004c001800d000a10ac216842f086210cc21c847908da128414a829d05420a8c15882b9037606f418681bf03860c4418a81c7039607440eb81dd0646078c19681e903de07d40fd82010c3605c43068503059215041a280750142025405480890136183c112821d042a0d341a382cf04060d040fe833b03ee07c40f5832f03ca0c9418f86130c46184413d817307ea0fc430f82c50c42129c30c46138002) (q (ReplayFast.packedGroup 1 0x44215842d085e0dfc1c584af086210cc21c847908da12840188033052a0a7415082a305620ae40dd81bd061a06fc0e18311062a071c0e581d103ae) (ReplayFast.packedGroup 0 0x800b0012004c001800d000e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x1000100002000000002006200008000010080000000041401011051000260 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000100002000000002006200008000010080000000041401011051000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x176416682c3060e0c040d381a28c3700040058003001a001c008800f085610b4217837f071612b425784b7086210cc21c8479087a1214236801f005200bc01b8039052a0a7415082a305620ae40dd81bd061a06fc0e18311062a071c0e581d103ae011c12e82490486182c0b9861d0c3618341dd83b304d2059c0b4816d075a11540b7817108b611a4237845d0b5e037c084813701de04440a980c1018e032406680d501b203cc07a80f7020605140a886190c2e0b4c2f882d9097e18541b585b7046a11c4226835d0c42089c311821f0512128c10b85ab0b4a18ac107828708c212542df8207055e137c27584fd063e187c2f5832504fe123c13a81e50a760cbc02b807d03d601cc04a81f100a601ec2b2857305820b1419f83388c17000400580090026000c006800700220014007842b085a10bc1be838b095610c4219843908f210f4236802f00660a5414e82a105460ac415c81bb037a0c340df81c306220c540e381cb03a2075c0ee832303c60cb40f481ef03ea07ec1008209079609e43058175088205ac0b7817108b611bc22e862f0a820fb4281850507d60fa4319853b00fa025403c8561078609fc167834b0c62089410e8353069a0b44105862d04060a0c25384e7096a07f40fb81f106660af424d84b90b9a1784085811101f518c60048013000e004425684af008e097411582310c620b741bb82410c2608cc1ad82d30a5a137416f82d906f60d9c1ba823e8c2700240098007002212bc023823906d208fc16c83750a5e0dec16f46318012004c0038011095a12bc02385310a4a148c16f82d905a60dec1ad8247046609041b4462d8002002c0048013000600340038011001e10ac216842f095a12bc2188433087211e42368295053a0a8415182b1057206ec023825d0492090c25f84bb09b60b4c16c836b046a0d74113862d0a2e14c431882df05360dec1858247061e09040e08613038a0d34189820b062e080c0e481fd039a07dc0e981f103b207ac0ef832f03ca0c92316c0010016000c006842b085a10bc2188433087211e42368295053a0a8415182b1057206ec0de830d037e070c1888315038e072c0e881d703ba0c8c0f1832d0c5a082c10181fd03ee07c419982bd096612e430846338002002c0038011085610bc1be838b095a0f241df856100ca01e40398095009a023c2a383cd0b0d1846000800b000600340038011085610b4217837d06fe0e2c2558431086610e423c843d08da00bc01b8295053a0a8415182b1057206ec0de830d037e070c1888315038e072c0e881d703ba0c8c0f1832d03d207bc0fa853b00fa025403c807b0ac218b413f820b040607f419d81f7058a07c42b6861106660a1c26f82bd0be6173407f8111021518c60078485086e11442d685b7028e054c09c462f8002002c0038011085610bc256843d009602bc03980b100ae01b4055853b0a8e0f241df83cd0b0d18b600080090026000c1be838b008e097428183e905ba15841bb83c304820b3c309834c8c5700040058007002212dc21c8479087a00dc2d585a5050e118424a843b0c4a031c0a480ef02a6037c07481410b6217c427a84b90bd518a6000800b0012004c001842b085a019412980730496012c1ba85410a060b72313c43d005209d42e4461f801610f401480370b5616941438495087611f42d8813702ba054c0b2815102b217ac13a85c88c3700040058009000600340038011001e10ac216837d06fe0e2c25b8431086610e423c843d090a1284014803700720a5c0bb8045037206dc0da81b302e618340b3816902da0f34225845502de05c415382ad08b611a4237845d053e0acc15285af01be042409b815d01de04440a981650182031c06480cd019e035406c80f301ea03dc081814502a2056430b86190be212fc2db84710982113416a829906120b840d882e5035e05f40d68181035606140d482e9034a0bb40c582f1031e064c17a81970c36187431082bb05f6066c0ce819f0c460a2425185ab0b4a0a1c230849508fa18942df84fd09d617ac13a85c90a76123c02b85d100e60afc025861f0a820fac2ec82c28c4b00040058003001a10cc21c846d08be16f2311c0010016000c006800f086211e424284a10ba6175424885d08c43000400580090026000c0068011086610e421e846d0942008c01b84b309d216fc22f85bd04de11842e085a90b4a167c14384a309da17ac29485330c061484302461f8002002c001800d00220e2c2198439087a11b418183010342068c17f830503360b2c17d84a30576169427484610b7e117c2de461d8002002c0048003000e0044215842d095a00ac1f482770a82157405780b10159186e00784850056129c30a84b504ee174a30cc0130022003c242850d0a1216da30bc0130022144c28785be8c1f00041bf838b058a15c422b83e50c1d1856000800b00060034007843108f2121425084b5094e17542e984910ba1184e0038011095612bc10e8355044a0b441ad84db04660da416c461180020dfc1c58033050615c2307c0010016004c001800d000e00441bf838b095612bc2198439087a11b4019803709be16342df82830ada143c2de828708c216a2306c27b02d5182e000800b0012000c002842b085a0df41c5843d0796152402f8077017201cc04a80bf009601f405a85410a760fb41f483bf0ac1) (ReplayFast.packedGroup 6 0xb242a08345009602bc0598073016202fc02f806d015602f42a484410a8e0f34222816902d618340b8817308d211bc22e847f0b16161c149841f07c60a2c1ea85970a561094167834d043a089431882d106aa089c11682330c1e0b6429284dd05ba0b4c1bb835d048208ec11a460f8012004c0038011095a011c12e824904860dac1b4823504820d741bb82d30a460b72318c0070022003c25684af096e10f4023825d049212fc25d84db05a60b641ad823306d209041b8837705b60b7428f860501da040c077811101ae042408685b10bfa180423185010bf5182e000800b0012004c001800d000e0044002800f085610b4217837d095a12bc25b8431086610e423c843d090a11b400b801b006e0a5414e82a105460ac415c81bb037a0c340df81c306220c540e381cb03a2075c0ee832303c60cb40f481ef03ea07ec100820904220864110861b04c2182c0b9861d0c1a059c0b4816d08961154222816f02e2152422d846908de117402f80a3049e16bc03980a90496037c08481370096015404e809f01de04440a985410182031c06480cd01aa036407980f501ee040c0a2815107de140c28283eb0c32185c31882d30be20b641128357097e185410e822f0c12183c10a836508e20cec10686210686188c28b84a305ba18ac2d585a506ea16fc143849504ca0db427e82c70af20f9c16d460b8002002c00480130006001c0088005001e10ac216842f06fa0e2c25584ad095e00ec30d82790c1605d41c68381072605ac0b7817108b611a4237845d0c6615840328079016a094c0398095017e012c026808d011e02e42a0854907de140c28284410c62151c11283cd0722161c14586250c5a086c1a9822305a212ec26d82d305b20d641188367047e091431483790a620b7a316c0010016000c006842b085a10bc2188433087211e421e846d006e0a5414e82a105460ac415c81bb037a0c340df81c306220c540e381cb03a2075c0ee832303c60cb40f481ef03ea07ec100820904260d2c10582cf04060d042bf81fd06760a1c0fb8337058a07c416083a106660b1c15e8495092e123c2d485cf028a054c09e462580660a0c31246338002002c0048003000e0044002800f085610b4217837d095a00ac30d83e904ee150402580af00e602c402f80ab015a15242af84410722151a312c001001600240098003001a001c0088005001e10ac216842f06fa12ac2568431086610e423c843d08da006c01a803700760a5414e82a105460ac415c81bb037a0c340df81c306220c540e381cb03a2075c0ee832303c60cb40f481ef03ea07ec10082090c36019403c80b500e6025405f804b009a0154045808d011e02e42a0854907de140c28283eb088218c42a38225079a0e442c383e305160f541db862505a20d4c109834b04160b3c101857f03fa0a1c2be81f7066e0a142ba81f10582099419985a9057a0514244849302a604f42e54625800e004400784ab087a12fc26d84e7096a17cc07580ff028603bc0888153018e04240a585b10b7e118c312461b8002002c0038011000a003c215842f06fa0e2c256843d090a006400e803b0c36098c1c68633077a0f2c13c817502d605c422d846908de117431686130c4e1584253806500f202d40398095017e013403f808f017214f42a48267088216b42a380f1079a04442c3810702120a2c2d2843b0b61184e000800b0012000c0038011000a003c215842d085e0df4256843d090a007401c803b05120fb42a0804b015e01cc058805900be01b4055853d0a92099c22085ad0a8e03c41e681110b0e041c084828b0b4a10ec2d8462d8002002c0048003000e0044002800f085610b4217837d095a0074015802d07d209dc2a0804b00ea02bc03980950162016402d805f00da021404380ab015a14f42a4855f04ce11041e7827d0a8e162c2c3826d076e0ed42b3854d0826103c2a146278002002c0048013000600340038011000a003c215842d085e0df41bf838b095612b42188433087211e4236801d004a00ec0218295053a0a8415182b1057206ec0de830d037e070c1888315038e072c0e881d703ba0c8c0f1832d03d207bc0fa856100ca01e405380b500e6025405480bf00960134027805300fe023c049809d0172150429e854907de140c28283eb04ce11043188547044a0f34136821d0b16161c10a829307c60a2c1db83b5041a158c2a68205081e09c42ce84110ada0b1419d833d040607dc19b820b03e20b0410981eb06660d4c19782bd05a20ca42598489091e0adc31385c3023204d409546338002002c0048013000600340038011000a003c215842d06fa0dfc1c584ad095e12dc218843908f210f4242846d094200dc14b8177008a06e40db81b5036605cc30e860d02ce05a40b683cd089611540b78171055a116c234846f08ba0a7c15982a50b5e037c084813701de04440a980c1018e032406680cf01a6035406c80f301ea03dc081814502a2186430b85f1097e18542db84710982110422682d50532188418482e10576188c0d882e50a2e128c0d7817d0c0616ac2d2862b035a06042958287092a16fc0c284eb09fa0ba430f85eb030e123c0c485d105de0afc0c6819105e6065417c819905fa067c3178541009602cc03980bf00be02f42a483f70b2d18be000800b0012000c006843308f212841f783eb0bda)) (q (ReplayFast.packedGroup 3 0x5ec077811102a605fc06080c70192033406780d301aa036407980f501ee040c0a28151030618642db861705ce11c426085f105d60ad416a861503120c2431082ef03620aec311818d035e145c2518191035a180c31585ab0b4a0bcc29585bf050e125417b84eb09fa0bec30f85eb0336123c0ce819f0c5e15042cb80b3017e02f2305c001001600240098003001a001c0088005001e10ac216842f06fa12ac25684af086210cc21c847908da128401c803b00860a5414e82a105460ac415c81bb037a0c340df81c306220c540e381cb03a2075c0ee832303c60cb40f481ef03ea07ec100804704ba186c305828907da) (q (ReplayFast.packedGroup 2 0x4c001800d000e0044002800f085610b41be837f071612b425784b7087211e421e848508da128400b8037052e05dc0bc8045037206dc0da81b30c36098430584bd07ee0f2c0b9861d0c1a059c0b4816d079a112c22a8447088605bc0b882a7055a116c234846f08ba0a7c15982a50b5e0b8c06f8109026e) (ReplayFast.packedGroup 0 0x800b0012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x1000100002000000002006200008000020080000000041401011051000260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000100002000000002006200008000020080000000041401011051000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x184422085b701e6044408381090b6616bc268844b04d210ec2d28267086e11cc30c832503be07640e981cd03920c5c18981c503820c3c185829b071a0af4199833503e20cbc19c832905820adc1dc8391071214f42a6805900e6013a30cc00100160014007838b08f210f424284c909ae007401b803b057218740b8845b08d211bc22e8611088216dc0798111020e04242d985af0516134421d85a90b4a0a1c133847303ca0cac19782b703d60cd41c481f1057a155419c80a5058202a41d780990ab518560048013008e0974123837706f60b7428382de8c270004005800900060014007842b085a0df41c5843d090a132426b861d02e211a4237845d0c22110421f85b701e6044408485af089605a413d8173009a02ac03980b100ca02bc2a083ed07d21582307c005001e121426484d70c3a05bc0b8845b08d211bc22e8611088216dc0948135022e16fc22f860e8c23004c0038011001e12bc30e816f02e2116c234846f08ba184430982d90c2a142430c80df01de185c2df860b0c3605cc0b3827a8c2f003c30e817108b611a422e86170c191856000800b0012004c001800d000e0044002800f085610b4217837d095612dc2188433087211e421e848508da132426b801d003e0a5414e82a105460ac415c81bb008e097430e816f02e2116c234846f08ba16dc30480e101e604a40af80ef022204d40b280d5020e0424090815b0b6616bc27c84d309a2112c231826908760b442f881690b521694291850b04f6099c21b8473094605cc30a83f50902182c16e84df06ee17e412084e506d2175c11984cf045a089c1aa8215041a08140ff81f903e607b419881e7064e187c14d830b061e07040e28313062e07240e681d303b2077c1908325055e0794195832f056e07ac1c4838703e2155419c8063058201cc1dc804f0a9d187e000800b00060034215842d085e0df42188433087211e42368295053a0a8415182b1057206ec0de830d037e070c1888315038e072c0e881d703ba0c8c0f1832d071a0af419981f106720b041dc83910a7a152c02c8073009d18760b6816a8c3700040058013000600340038011001e12dc2188433087211e421e846d0992135c01180270a12186406f8115026e03bc09a81530182030c06380c90196035409881450b6a17c4136844b08e2130422684d302da17d40b784cf099a117c2de826f08c217042d4859f09da09cc2e246198002002c001800d000e004400784b7086210e423c843d08da13242d985af09a6112c2f885b5023e04d409346178002002c001800d000e004400784b7086210e423c843d090a11b426484d7006e030c06680d50b6a17c4136844b0982134c27e84e909ce05d42d782790212045409b8111026a054c07b8131028a05442fa84cf099a185c2e984a30b4a16ac24a82870bd5185e000800b000600342188479094200ac13b85d08c2b000400580090026000c006800700220014007842b085a10bc1be84ab095e12dc2188433087211e421e848508da128426484d7006e0a5414e82a105460ac415c81bb037a0c340df81c306220c540e381cb03a2075c0ee832303c60cb40f481ef03ea07ec10082090422011c12e816702d605bc0b8827b08b611a4237845d02e6184416c86130c1618342db860901c203cc1fa8481090603bc08880d5020e04242d985af09a6112c21d82d10be20aac2d483510a4614b418e828704460b740ec822906ee077c1178241064a0d941b481e5047a08cc1978373045a07ac11381f106aa07dc10a81fd0406082c1a3834d05920b3c1f785050afe0b7c12c83788c1b00040058013000600340038011001e12dc218843908f210f423684c90a12183407780df0b6616bc269844b0be216d408f8135024d1836000800b0026000c00680070022003c25b8431086610e423c843d08da128426484d7006200d401b80c3018a033c06880d501b216d42f8844b09a613f428e84e70b5e180c08a81370a4e04d40a98131028a05442fa85f7099a14e429b85350b7210d423d85a9050e17ac14285e705021762305c60b08be16fa309c0130022003c24284c909ae045c09a81290b6e1424309460b8002002c0098003001a001c008800f096e10c421c8479087a121423684c909ae182c30785b70a12184c2df860d01de037c2d985af09a6112c2f885b5023e04d4093460d8002002c001800d000e004400784ab096e10c4219843908f210f423684c909ae008c06080c3018e032406580d50b6a16f42f8844b04de134c2d78109022a044409a80ff026217cc259860c8c2700040058003001a003c2188439087a11b426480e301ea03bc08880c3021216d422585ae8c2300040058013000600340038011001e10c421c843d090a11b426484d70a26137428785bf01c603d408b80ef022204d40618109025216bc2db844b0b69183e000800b000600340078433087210f423684c901c203cc09480ef022204d40638109022e16bc2df84630b791836000800b0026000c00680070022003c25584b7086610e423c843d08da132426b802709c2143c2de85f108c2134c2f985a9091617d426284d9098617042cf84ed04e61712305c0010016004c001800d0022003c2188433087210f4242846d0992135c06d8107028a03bc08881530186031c07980f5026e16dc2df85af0a1216d428784650b79) (q (ReplayFast.packedGroup 4 0x400580090026000c006800700220014007842b085a10bc25584ad095e12dc2188433087211e421e848508da132426b802f052a0a7415082a305620ae40dd81bd061a06fc0e18311062a071c0e581d103ae0774191861d02de05c422d846908de117430884410b6e0384079812902be03bc088813502ca035408381090242056c2d985af09f2134c231843b05a216a42d2847309460b642f885230a5a142c30784df0bf213942eb827f099e184c2a3861504820da4119822d044e0d5410a820d040a07fc0fc81f303da0cc40f383270c2e0abc30c838707b20adc16d832906de0cbc1b381eb046207c411581f7044a07f41a982030426082a30bc0010016000c0068005001e10ac216842f086210cc21c8479087a121423684c909ae0a5414e82a105460ac415c81bb037a0c340df81c306220c540e381cb03a2075c30e817108b611a4237845d0c2211042db80f30222041c08485b30b5e134421d85a5086e0c7c190832503b207940e9832f039a0cd40e482bd062e0e34189829b038a0c2c0e0830e8c3300040058003001a0014007842b085a10bc1be8431086610e423c843d090a11b426484d7003a007c14a829d05420a8c15882b9037606f418681bf03860c4418a81c7039607440eb81dd0646078c196861d02e2116c234846f08ba) (ReplayFast.packedGroup 1 0x4c0088005001e121426484d70c3a05c422d846908de117430884410b6e04a409a81170c1e144c28785be8c1f)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x2000100002000000002006200008000010080000000041401011051000260 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000100002000000002006200008000010080000000041401011051000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x3d0519)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x2000000000000000000000000000000020000000000000000000000000000 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x2104d5)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x2000000000000000000000000000000020000000000 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j9.mp) (eq.mp a))
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b79 : plus l z d 79 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b14 : plus l z d 14 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b30 : plus l z d 30 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 30 = true ↔ (∃ i,(z i).2.val=29 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 29 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b18 : plus l z d 18 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 18 = true ↔ (∃ i,(z i).2.val=17 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 17 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j14.mp) (eq.mp a))
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j16.mpr trivial)
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  by_cases h_84 : (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1)
  ·
    have b84 : plus l z d 84 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 19 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_84)
    by_cases h_20 : (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1)
    ·
      have b20 : plus l z d 20 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 19 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_20)
      exact peel_all [41,169] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b20,b84]) rfl
    ·
      have b20 : plus l z d 20 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 19 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
      by_cases h_120 : (∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1)
      ·
        have b120 : plus l z d 120 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 120 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 55 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_120)
        by_cases h_56 : (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1)
        ·
          have b56 : plus l z d 56 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 55 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_56)
          exact peel_all [113,241] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b56,b120]) rfl
        ·
          have b56 : plus l z d 56 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 55 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_56) (eq.mp a))
          exact peel_all [5,6,9,24,28,30,36,40,48,58,60,66,103,112,135,153,157,158,169,205,224,241] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b14,b15,b18,b20,b24,b29,b30,b33,b51,b56,b67,b76,b78,b79,b84,b102,b112,b120]) rfl
      ·
        have b120 : plus l z d 120 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 120 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 55 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_120) (eq.mp a))
        by_cases h_56 : (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1)
        ·
          have b56 : plus l z d 56 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 55 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_56)
          exact peel_all [5,6,9,24,28,30,36,40,48,58,60,66,103,113,135,153,157,158,169,205,224,240] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b14,b15,b18,b20,b24,b29,b30,b33,b51,b56,b67,b76,b78,b79,b84,b102,b112,b120]) rfl
        ·
          have b56 : plus l z d 56 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 56 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 55 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_56) (eq.mp a))
          exact peel_all [5,6,9,24,28,30,36,40,48,58,60,66,103,112,135,153,157,158,169,205,224,240] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b14,b15,b18,b20,b24,b29,b30,b33,b51,b56,b67,b76,b78,b79,b84,b102,b112,b120]) rfl
  ·
    have b84 : plus l z d 84 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 19 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_84) (eq.mp a))
    by_cases h_20 : (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1)
    ·
      have b20 : plus l z d 20 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 19 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_20)
      by_cases h_106 : (∃ i,(z i).2.val=41 ∧ (z i).1≠(z 0).1)
      ·
        have b106 : plus l z d 106 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 106 = true ↔ (∃ i,(z i).2.val=41 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 41 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_106)
        by_cases h_42 : (∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1)
        ·
          have b42 : plus l z d 42 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 42 = true ↔ (∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 41 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_42)
          exact peel_all [85,213] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b42,b106]) rfl
        ·
          have b42 : plus l z d 42 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 42 = true ↔ (∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 41 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_42) (eq.mp a))
          exact peel_all [5,9,24,28,30,36,41,48,58,60,66,84,103,135,153,157,158,168,205,213,224] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b14,b15,b18,b20,b24,b29,b30,b33,b42,b51,b67,b76,b78,b79,b84,b102,b106,b112]) rfl
      ·
        have b106 : plus l z d 106 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 106 = true ↔ (∃ i,(z i).2.val=41 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 41 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_106) (eq.mp a))
        by_cases h_42 : (∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1)
        ·
          have b42 : plus l z d 42 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 42 = true ↔ (∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 41 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_42)
          exact peel_all [5,9,24,28,30,36,41,48,58,60,66,85,103,135,153,157,158,168,205,212,224] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b14,b15,b18,b20,b24,b29,b30,b33,b42,b51,b67,b76,b78,b79,b84,b102,b106,b112]) rfl
        ·
          have b42 : plus l z d 42 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 42 = true ↔ (∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 41 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_42) (eq.mp a))
          exact peel_all [5,9,24,28,30,36,41,48,58,66,84,103,135,153,157,158,168,205,212] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b14,b15,b18,b20,b24,b29,b33,b42,b51,b67,b76,b78,b79,b84,b102,b106]) rfl
    ·
      have b20 : plus l z d 20 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 19 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
      exact peel_all [5,6,9,24,28,30,36,40,48,58,60,66,103,135,153,157,158,168,205,224] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b14,b15,b18,b20,b24,b29,b30,b33,b51,b67,b76,b78,b79,b84,b102,b112]) rfl
