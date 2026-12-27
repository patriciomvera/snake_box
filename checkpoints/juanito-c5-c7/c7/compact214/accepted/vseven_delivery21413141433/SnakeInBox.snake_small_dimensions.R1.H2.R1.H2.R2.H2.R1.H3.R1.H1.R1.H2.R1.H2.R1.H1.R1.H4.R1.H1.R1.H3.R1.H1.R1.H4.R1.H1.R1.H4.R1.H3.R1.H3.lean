import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 101716973740085)) (leaf 57613155)) (.fork (.fork (leaf 4440547) (leaf 140204713140347)) (leaf 471966950177))) (.fork (.fork (.fork (leaf 4243763) (leaf 133606032564323)) (leaf 52615184480)) (.fork (.fork (leaf 54712833) (leaf 1074605100974805312646807699506)) (leaf 69826975162455)))) (.fork (.fork (.fork (.fork (leaf 679) (leaf 123705863938201)) (leaf 41877512257)) (.fork (.fork (leaf 4538777) (leaf 841863304062557165278745624596)) (leaf 51132995575837))) (.fork (.fork (.fork (leaf 4358523) (leaf 138004481400955)) (leaf 455456154355)) (.fork (leaf 56318661) (leaf 96210421899303))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 26] (by decide)) (by decide +kernel))⟩,(monoC true 27 7 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 27 55 7 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 113812943986823)) (leaf 58384669)) (.fork (.fork (leaf 4489627) (leaf 767577834835439091427274178582)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4292891) (leaf 136904835670185)) (leaf 443375084243)) (.fork (.fork (leaf 55401045) (leaf 1188499817268455153417691201632)) (leaf 86322064891931)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 130303738617901)) (leaf 46173003905)) (.fork (.fork (leaf 53762445) (leaf 990405230067978467210733617168)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4424081) (leaf 139105066770555)) (leaf 464449839883)) (.fork (leaf 56892171) (leaf 97318524526737))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,(endC h 13 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 105015105675311)) (leaf 58006419)) (.fork (.fork (leaf 4456953) (leaf 688339999733882083300511727622)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4260225) (leaf 134705812644067)) (leaf 435857973953)) (.fork (.fork (leaf 55040553) (leaf 1119161876109595754168954421316)) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 123710025097375)) (leaf 43354087511)) (.fork (.fork (leaf 5014111) (leaf 891386950410734484999132217384)) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 4407743) (leaf 138005018599635)) (leaf 460154348287)) (.fork (leaf 56564451) (leaf 96216999387271))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,(monoC true 29 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel))⟩,(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 21 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 120406925860891)) (leaf 38118957065)) (.fork (.fork (leaf 4506025) (leaf 822053845287203942044074016780)) (leaf 44531361898505))) (.fork (.fork (.fork (leaf 4309325) (leaf 137997233135739)) (leaf 450892194535)) (.fork (.fork (leaf 55958169) (leaf 1247920940039705221736103870584)) (leaf 91819355463811)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 132503030849709)) (leaf 49796268086)) (.fork (.fork (leaf 54483429) (leaf 1015176725534081272640691126410)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4424189) (leaf 140204577906811)) (leaf 467537224469)) (.fork (leaf 57219891) (leaf 99517413531813))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩,(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨⟨(monoC true 18 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 25 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 103915728511021)) (leaf 57809787)) (.fork (.fork (leaf 4456849) (leaf 653673446877058986333161201670)) (leaf 473577759523))) (.fork (.fork (.fork (leaf 4260119) (leaf 134702322573365)) (leaf 53823291506)) (.fork (.fork (leaf 54876693) (leaf 1084509830362490931463398277174)) (leaf 70927023808577)))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 123709622395033)) (leaf 42817151055)) (.fork (.fork (leaf 4555177) (leaf 846815668756404478836625424406)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4407711) (leaf 138004750229731)) (leaf 457066963705)) (.fork (leaf 56498907) (leaf 96211495673899))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩,(monoC true 28 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 118211393151111)) (leaf 58384717)) (.fork (.fork (leaf 4489713) (leaf 792339658304644129070137081888)) (leaf 35738356211759))) (.fork (.fork (.fork (leaf 4292993) (leaf 136905641074869)) (leaf 444985893593)) (.fork (.fork (leaf 55777923) (leaf 1228113899115946189564484649072)) (leaf 88521223397517)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 130307497681093)) (leaf 48051224604)) (.fork (.fork (leaf 54303183) (leaf 1010224359954776731096469012504)) (leaf 66528440279127))) (.fork (.fork (.fork (leaf 4424109) (leaf 140200551833775)) (leaf 466060649233)) (.fork (leaf 57056031) (leaf 99513654485043))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(endC h 37 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨⟨(monoC true 17 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel))⟩,(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 107211444477955)) (leaf 58203051)) (.fork (.fork (leaf 4473267) (leaf 747749031476021552104815771662)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4276563) (leaf 136901614280857)) (leaf 440556167885)) (.fork (.fork (leaf 55220799) (leaf 1148880900271092483464258256976)) (leaf 78624276406403)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 125906229502117)) (leaf 44562194537)) (.fork (.fork (leaf 53188935) (leaf 945862961526514563876414799934)) (leaf 62127843418129))) (.fork (.fork (.fork (leaf 4407791) (leaf 139104127590573)) (leaf 461765157637)) (.fork (leaf 56728311) (leaf 96218744217647))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,(monoC true 30 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(incC true 6 13 4 (by decide +kernel))⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 121506840682651)) (leaf 40132468775)) (.fork (.fork (leaf 4522419) (leaf 827006209981051255601953849414)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4334095) (leaf 138001528610971)) (leaf 452368769771)) (.fork (leaf 56138415) (leaf 95119231787051)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 132506252353743)) (leaf 51407077454)) (.fork (.fork (leaf 54548973) (leaf 1049828770395719859609753681960)) (leaf 69823350956079))) (.fork (.fork (.fork (leaf 4440493) (leaf 140204578857083)) (leaf 470490374939)) (.fork (leaf 57285435) (leaf 100615582834823))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 102814874558491)) (leaf 57645927)) (.fork (.fork (leaf 4440571) (leaf 141304224751841)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4243797) (leaf 134702322065461)) (leaf 53286355050)) (.fork (.fork (leaf 54843921) (leaf 1084492905179650891422031331382)) (leaf 70926889607285)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 123709085573265)) (leaf 42414448713)) (.fork (.fork (leaf 4538833) (leaf 846815667870933741150711365654)) (leaf 52232775720983))) (.fork (.fork (.fork (leaf 4407687) (leaf 138004481728683)) (leaf 455724622579)) (.fork (leaf 56351433) (leaf 96211495673871))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,(monoC true 27 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 118207768879239)) (leaf 58384693)) (.fork (.fork (leaf 4489633) (leaf 792339655980340863884071403552)) (leaf 35737953558581))) (.fork (.fork (.fork (leaf 4292929) (leaf 136904835899593)) (leaf 443643552467)) (.fork (.fork (leaf 55433817) (leaf 1198399711211152762293703704676)) (leaf 87421711769627)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 130303739076653)) (leaf 47245819920)) (.fork (.fork (leaf 53942691) (leaf 990414902064898750246649135120)) (leaf 66524816023605))) (.fork (.fork (.fork (leaf 4424097) (leaf 139105067163771)) (leaf 464718308107)) (.fork (leaf 56924943) (leaf 99509627953203))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(endC h 25 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 8 16 5 (by decide +kernel))⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 105015240155183)) (leaf 58039191)) (.fork (.fork (leaf 4473241) (leaf 703197093815532109814848192524)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4276489) (leaf 135804250415303)) (leaf 437468783299)) (.fork (.fork (leaf 55073325) (leaf 1129071441200555326253214793800)) (leaf 72022507954179)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 124801751244899)) (leaf 43756789853)) (.fork (.fork (leaf 5021876) (leaf 931005867666333557036501631032)) (leaf 59929625501773))) (.fork (.fork (.fork (leaf 4407775) (leaf 138005287166179)) (leaf 461496689413)) (.fork (leaf 56695539) (leaf 96218475782191))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 95, 23] (by decide)) (by decide +kernel))⟩,(monoC true 29 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 120407194820635)) (leaf 38655893521)) (.fork (.fork (leaf 4506083) (leaf 827006209981051255051862458382)) (leaf 44535523155985))) (.fork (.fork (.fork (leaf 4325661) (leaf 138001260109979)) (leaf 451160662759)) (.fork (.fork (leaf 55990941) (leaf 1257824460501553204927940493436)) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 132506252353681)) (leaf 50601672770)) (.fork (.fork (leaf 54516201) (leaf 1025081454921766890906921844766)) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4440461) (leaf 140204578660475)) (leaf 467805692693)) (.fork (leaf 57252663) (leaf 99517816021045))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 13 26 6 (by decide +kernel))⟩,⟨⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 103915996995637)) (leaf 57842559)) (.fork (.fork (leaf 4456873) (leaf 673482905652448238364382052364)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4260183) (leaf 134705544077493)) (leaf 54494462076)) (.fork (.fork (leaf 54909465) (leaf 1084509830362490931464203714710)) (leaf 70927023825015)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 123709622509721)) (leaf 43085619283)) (.fork (.fork (leaf 4555257) (leaf 851768033450251791294590943256)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4407731) (leaf 138005018534011)) (leaf 457335431929)) (.fork (leaf 56531679) (leaf 96214716899371))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩,(monoC true 28 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 119311307448473)) (leaf 58384767)) (.fork (.fork (leaf 4497955) (leaf 822053844696854088489839919116)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4309265) (leaf 137997098901595)) (leaf 445254361817)) (.fork (.fork (leaf 55810695) (leaf 1242968575382764907675556429942)) (leaf 89619258433539)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 131403384741935)) (leaf 48453926946)) (.fork (.fork (leaf 54335955) (leaf 1010224360840251973481186525208)) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4424177) (leaf 140203907735727)) (leaf 466329117457)) (.fork (leaf 57088803) (leaf 99516339658901))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(endC h 62 true (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 9 19 6 (by decide +kernel))⟩,⟨⟨(monoC true 17 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 109411541508227)) (leaf 58383297)) (.fork (.fork (leaf 4473271) (leaf 762606125262424593148619816980)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4276585) (leaf 136903762026649)) (leaf 442032743119)) (.fork (.fork (leaf 55253571) (leaf 1183547452611514839356069757022)) (leaf 83022725570691)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 128108474212521)) (leaf 45501833335)) (.fork (.fork (leaf 53582199) (leaf 965653078595662189055595044870)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4407803) (leaf 139104933028021)) (leaf 463107498759)) (.fork (leaf 56859399) (leaf 97318524280879))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,(monoC true 31 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 7 14 4 (by decide +kernel))⟩,⟨⟨(monoC true 14 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 23 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 122610110881991)) (leaf 41206341687)) (.fork (.fork (leaf 4522489) (leaf 841863303177095435342177665044)) (leaf 48933703852041))) (.fork (.fork (.fork (leaf 4342101) (leaf 138003542139035)) (leaf 452637237995)) (.fork (leaf 56171187) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 132507057823917)) (leaf 51944013910)) (.fork (.fork (leaf 54680061) (leaf 1059748007188411278803332268172)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4440517) (leaf 140204578889951)) (leaf 470758843163)) (.fork (leaf 57449295) (leaf 101716972740661))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 101717107974297)) (leaf 57629541)) (.fork (.fork (leaf 4440549) (leaf 141304224686305)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4243789) (leaf 133606435217507)) (leaf 52883652708)) (.fork (.fork (leaf 54729219) (leaf 1079557465668652625655670014100)) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 681) (leaf 123705863954585)) (leaf 42280214599)) (.fork (.fork (leaf 4538825) (leaf 841863304062557166928214392852)) (leaf 52232641372183))) (.fork (.fork (.fork (leaf 4366867) (leaf 138004481663099)) (leaf 455590388467)) (.fork (leaf 56335047) (leaf 96210556149775))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,(monoC true 27 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [47, 35, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 117110136316053)) (leaf 58384685)) (.fork (.fork (leaf 4489631) (leaf 767577834835439091427274276902)) (leaf 35737416622125))) (.fork (.fork (.fork (leaf 4292893) (leaf 136904835899561)) (leaf 443509318355)) (.fork (.fork (leaf 55417431) (leaf 1193447346517305449837751713954)) (leaf 87421443301511)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 130303738880045)) (leaf 46843117578)) (.fork (.fork (leaf 53926305) (leaf 990414902064831194602836918288)) (leaf 65428391780451))) (.fork (.fork (.fork (leaf 4424089) (leaf 139105067032699)) (leaf 464584073995)) (.fork (leaf 56908557) (leaf 97318524526761))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,(endC h 21 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 105015105904687)) (leaf 58022805)) (.fork (.fork (leaf 4465183) (leaf 698225385127853240133640929290)) (leaf 475457037097))) (.fork (.fork (.fork (leaf 4268551) (leaf 135802505322675)) (leaf 437334549187)) (.fork (.fork (leaf 55056939) (leaf 1124119076801887445821395845190)) (leaf 72020360470531)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 124801482793059)) (leaf 43488321625)) (.fork (.fork (leaf 5021748) (leaf 926053502972490749277473783862)) (leaf 59929625469003))) (.fork (.fork (.fork (leaf 4407751) (leaf 138005152948451)) (leaf 460288582399)) (.fork (leaf 56679153) (leaf 96217938911367))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,(monoC true 29 10 (by decide))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 43, 27, 123] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 19 38 8 (by decide +kernel))⟩,⟨(monoC true 22 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 120407060602907)) (leaf 38521659407)) (.fork (.fork (leaf 4506055) (leaf 822053845287203943693542785036)) (leaf 44535120453641))) (.fork (.fork (.fork (leaf 4325659) (leaf 138001260044443)) (leaf 451026428647)) (.fork (.fork (leaf 55974555) (leaf 1252872095844639916863203786938)) (leaf 95115071037483)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 132505178546321)) (leaf 50064736314)) (.fork (.fork (leaf 54499815) (leaf 1020129090227928585098253926428)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4432411) (leaf 140204578398331)) (leaf 467671458581)) (.fork (leaf 57236277) (leaf 99517815234611))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨⟨(monoC true 18 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 103915996946589)) (leaf 57826173)) (.fork (.fork (leaf 4456857) (leaf 668530540958528860065840054278)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4260161) (leaf 134702859460661)) (leaf 54225993848)) (.fork (.fork (leaf 54893079) (leaf 1084509830362490931464203583542)) (leaf 70927023824991)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 123709622493337)) (leaf 42951385169)) (.fork (.fork (leaf 4555189) (leaf 846815668756404478836625522758)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4407727) (leaf 138005018271867)) (leaf 457201197817)) (.fork (leaf 56515293) (leaf 96214716899343))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩,(monoC true 28 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 119310502125765)) (leaf 58384725)) (.fork (.fork (leaf 4489725) (leaf 817101480593356630685620125706)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4301323) (leaf 136905775554777)) (leaf 445120127705)) (.fork (.fork (leaf 55794309) (leaf 1228113899115955198962762645616)) (leaf 88521357598865)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 130307766132963)) (leaf 48185458718)) (.fork (.fork (leaf 54319569) (leaf 1010224360840220446634527490072)) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4424117) (leaf 140202833862815)) (leaf 466194883345)) (.fork (leaf 57072417) (leaf 99513654517813))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel))⟩,(endC h 41 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 108] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩,(carry (missingC h 14 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 109411004637315)) (leaf 58219437)) (.fork (.fork (leaf 4473269) (leaf 757673105447744466510940487698)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4276565) (leaf 136903761928345)) (leaf 441898509007)) (.fork (.fork (leaf 55237185) (leaf 1158785629363652716749034520660)) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 127008827564131)) (leaf 44964896879)) (.fork (.fork (leaf 53565813) (leaf 950815326183454880137596502112)) (leaf 62127843418185))) (.fork (.fork (.fork (leaf 4407799) (leaf 139104664461493)) (leaf 461899391749)) (.fork (leaf 56744697) (leaf 97318390243373))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩,(monoC true 30 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 7 14 3 (by decide +kernel))⟩,⟨⟨(monoC true 14 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 20 41 9 (by decide +kernel))⟩,⟨(monoC true 22 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 122609573945543)) (leaf 40669405231)) (.fork (.fork (leaf 4522423) (leaf 836910939368709853920291733522)) (leaf 48933166964745))) (.fork (.fork (.fork (leaf 4342043) (leaf 138003407855771)) (leaf 452503003883)) (.fork (leaf 56154801) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 132506789388457)) (leaf 51809779796)) (.fork (.fork (leaf 54663675) (leaf 1049843277800703140339202981928)) (leaf 69825364418639))) (.fork (.fork (.fork (leaf 4440501) (leaf 140204578889919)) (leaf 470624609051)) (.fork (leaf 57432909) (leaf 100617059360903))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 102815008776219)) (leaf 57662313)) (.fork (.fork (leaf 4440573) (leaf 141304358969585)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4260113) (leaf 134702322327605)) (leaf 53689057392)) (.fork (.fork (leaf 54860307) (leaf 1084509830141125496230477217846)) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 123709622067353)) (leaf 42548682827)) (.fork (.fork (leaf 4538837) (leaf 846815668756404478286534066198)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4407707) (leaf 138004616012003)) (leaf 455858856691)) (.fork (leaf 56367819) (leaf 96211495673895))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩,(monoC true 27 10 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h true),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 118210990497927)) (leaf 58384705)) (.fork (.fork (leaf 4489697) (leaf 792339658304644127970357018656)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4292987) (leaf 136905372803301)) (leaf 443777786579)) (.fork (.fork (leaf 55450203) (leaf 1223161534459014884902752075886)) (leaf 88521223381137)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 130303739125805)) (leaf 47380054034)) (.fork (.fork (leaf 53959077) (leaf 1010214688548219814063071363096)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4424105) (leaf 139105067229307)) (leaf 464852542219)) (.fork (leaf 57039645) (leaf 99509896388659))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(endC h 31 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,(incC true 8 16 6 (by decide +kernel))⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 24 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 105015642808479)) (leaf 58186665)) (.fork (.fork (leaf 4473257) (leaf 742796666782183246296282071052)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4276531) (leaf 135804653068487)) (leaf 440421933773)) (.fork (.fork (leaf 55089711) (leaf 1129071441495703231432567619656)) (leaf 76425118900227)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 124802288115811)) (leaf 43891023967)) (.fork (.fork (leaf 53002939) (leaf 935920755438411884356153589818)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4407779) (leaf 139100905971885)) (leaf 461630923525)) (.fork (leaf 56711925) (leaf 96218610196615))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩,(monoC true 30 9 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)) (by decide +kernel))⟩,(incC true 6 13 3 (by decide +kernel))⟩,⟨⟨(monoC true 13 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 120409073868827)) (leaf 39058595863)) (.fork (.fork (leaf 4522393) (leaf 827006209981051255601953816590)) (leaf 44535523156041))) (.fork (.fork (.fork (leaf 4325697) (leaf 138001394393243)) (leaf 451294896871)) (.fork (.fork (leaf 56007327) (leaf 2431034422976244434814670925645829369170640906)) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 132506252353737)) (leaf 51004375112)) (.fork (.fork (leaf 54532587) (leaf 1030033819615609698666218127392)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4440477) (leaf 140204578791547)) (leaf 470356140827)) (.fork (leaf 57269049) (leaf 99517816152117))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,(incC true 13 26 7 (by decide +kernel))⟩,⟨⟨(monoC true 18 8 (by decide)),(carry (leavePort h 12 (sub (by decide)) [14, 15, 9, 5, 29, 45, 78, 79, 73, 69, 93, 109] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 26 52 6 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 105014166282395)) (leaf 57990033)) (.fork (.fork (leaf 4456887) (leaf 688339998553290462583100424198)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4260199) (leaf 134705544192197)) (leaf 54628696190)) (.fork (.fork (leaf 55024167) (leaf 1104319288916514748262704726078)) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 123709890928797)) (leaf 43219853397)) (.fork (.fork (leaf 4563499) (leaf 886434585716887172541300916262)) (leaf 57729796874249))) (.fork (.fork (.fork (leaf 4407735) (leaf 138005018599603)) (leaf 460020114175)) (.fork (leaf 56548065) (leaf 96214717030447))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)) (by decide +kernel))⟩,(monoC true 29 8 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 27, 75] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel))⟩,(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 19 38 6 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 119311441764505)) (leaf 58399683)) (.fork (.fork (leaf 4505991) (leaf 822053845287149898848545570828)) (leaf 43433863553039))) (.fork (.fork (.fork (leaf 4309323) (leaf 137997233119323)) (leaf 445388595929)) (.fork (.fork (leaf 55827081) (leaf 1247920940039696207939779362936)) (leaf 91818818592899)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 131405666967751)) (leaf 48856629288)) (.fork (.fork (leaf 54352341) (leaf 1010224360840251973481320742936)) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4424185) (leaf 140204444672183)) (leaf 467402990357)) (.fork (leaf 57105189) (leaf 99516876496949))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel))⟩,(monoC true 31 11 (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,(incC true 9 19 7 (by decide +kernel))⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩,(incC true 24 49 6 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 113811198697607)) (leaf 58384657)) (.fork (.fork (leaf 4489617) (leaf 767577832769376733023948816406)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4276601) (leaf 136904298930329)) (leaf 442166977231)) (.fork (.fork (leaf 55269957) (leaf 1188490447982663666200514658400)) (leaf 85218258296859)))) (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 129207986053219)) (leaf 45636067449)) (.fork (.fork (leaf 53746059) (leaf 980510172086854270676569718796)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 4424077) (leaf 139105066262651)) (leaf 463241732871)) (.fork (leaf 56875785) (leaf 97318524477487))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩,(endC h 7 true (by decide))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 7 14 5 (by decide +kernel))⟩,⟨⟨(monoC true 14 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 123705863905425)) (leaf 41743278143)) (.fork (.fork (leaf 4530727) (leaf 841863304062539150880236142612)) (leaf 48934106603603))) (.fork (.fork (.fork (leaf 4358453) (leaf 138003676356763)) (leaf 452771472107)) (.fork (leaf 56187573) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 132507192074449)) (leaf 52212482138)) (.fork (.fork (leaf 54696447) (leaf 1064700371882249584611865968782)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4440533) (leaf 140204578889967)) (leaf 470893077275)) (.fork (leaf 57465681) (leaf 101716973658265))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,(incC true 14 28 7 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 101716973740085)) (leaf 57613155)) (.fork (.fork (leaf 4440547) (leaf 140204713140347)) (leaf 471966950177))) (.fork (.fork (.fork (leaf 4243763) (leaf 133606032564323)) (leaf 52615184480)) (.fork (.fork (leaf 54712833) (leaf 1074605100974805312646807699506)) (leaf 69826975162455)))) (.fork (.fork (.fork (.fork (leaf 679) (leaf 123705863938201)) (leaf 41877512257)) (.fork (.fork (leaf 4538777) (leaf 841863304062557165278745624596)) (leaf 51132995575837))) (.fork (.fork (.fork (leaf 4358523) (leaf 138004481400955)) (leaf 455456154355)) (.fork (leaf 56318661) (leaf 96210421899303))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 113812943986823)) (leaf 58384669)) (.fork (.fork (leaf 4489627) (leaf 767577834835439091427274178582)) (leaf 29140078338053))) (.fork (.fork (.fork (leaf 4292891) (leaf 136904835670185)) (leaf 443375084243)) (.fork (.fork (leaf 55401045) (leaf 1188499817268455153417691201632)) (leaf 86322064891931)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 130303738617901)) (leaf 46173003905)) (.fork (.fork (leaf 53762445) (leaf 990405230067978467210733617168)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4424081) (leaf 139105066770555)) (leaf 464449839883)) (.fork (leaf 56892171) (leaf 97318524526737)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 105015105675311)) (leaf 58006419)) (.fork (.fork (leaf 4456953) (leaf 688339999733882083300511727622)) (leaf 475322802985))) (.fork (.fork (.fork (leaf 4260225) (leaf 134705812644067)) (leaf 435857973953)) (.fork (.fork (leaf 55040553) (leaf 1119161876109595754168954421316)) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 123710025097375)) (leaf 43354087511)) (.fork (.fork (leaf 5014111) (leaf 891386950410734484999132217384)) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 4407743) (leaf 138005018599635)) (leaf 460154348287)) (.fork (leaf 56564451) (leaf 96216999387271))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 120406925860891)) (leaf 38118957065)) (.fork (.fork (leaf 4506025) (leaf 822053845287203942044074016780)) (leaf 44531361898505))) (.fork (.fork (.fork (leaf 4309325) (leaf 137997233135739)) (leaf 450892194535)) (.fork (.fork (leaf 55958169) (leaf 1247920940039705221736103870584)) (leaf 91819355463811)))) (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 132503030849709)) (leaf 49796268086)) (.fork (.fork (leaf 54483429) (leaf 1015176725534081272640691126410)) (leaf 67626341195803))) (.fork (.fork (.fork (leaf 4424189) (leaf 140204577906811)) (leaf 467537224469)) (.fork (leaf 57219891) (leaf 99517413531813))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 103915728511021)) (leaf 57809787)) (.fork (.fork (leaf 4456849) (leaf 653673446877058986333161201670)) (leaf 473577759523))) (.fork (.fork (.fork (leaf 4260119) (leaf 134702322573365)) (leaf 53823291506)) (.fork (.fork (leaf 54876693) (leaf 1084509830362490931463398277174)) (leaf 70927023808577)))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 123709622395033)) (leaf 42817151055)) (.fork (.fork (leaf 4555177) (leaf 846815668756404478836625424406)) (leaf 56630151028807))) (.fork (.fork (.fork (leaf 4407711) (leaf 138004750229731)) (leaf 457066963705)) (.fork (leaf 56498907) (leaf 96211495673899))))) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 118211393151111)) (leaf 58384717)) (.fork (.fork (leaf 4489713) (leaf 792339658304644129070137081888)) (leaf 35738356211759))) (.fork (.fork (.fork (leaf 4292993) (leaf 136905641074869)) (leaf 444985893593)) (.fork (.fork (leaf 55777923) (leaf 1228113899115946189564484649072)) (leaf 88521223397517)))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 130307497681093)) (leaf 48051224604)) (.fork (.fork (leaf 54303183) (leaf 1010224359954776731096469012504)) (leaf 66528440279127))) (.fork (.fork (.fork (leaf 4424109) (leaf 140200551833775)) (leaf 466060649233)) (.fork (leaf 57056031) (leaf 99513654485043)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 107211444477955)) (leaf 58203051)) (.fork (.fork (leaf 4473267) (leaf 747749031476021552104815771662)) (leaf 476933612333))) (.fork (.fork (.fork (leaf 4276563) (leaf 136901614280857)) (leaf 440556167885)) (.fork (.fork (leaf 55220799) (leaf 1148880900271092483464258256976)) (leaf 78624276406403)))) (.fork (.fork (.fork (.fork (leaf 4211027) (leaf 125906229502117)) (leaf 44562194537)) (.fork (.fork (leaf 53188935) (leaf 945862961526514563876414799934)) (leaf 62127843418129))) (.fork (.fork (.fork (leaf 4407791) (leaf 139104127590573)) (leaf 461765157637)) (.fork (leaf 56728311) (leaf 96218744217647))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 121506840682651)) (leaf 40132468775)) (.fork (.fork (leaf 4522419) (leaf 827006209981051255601953849414)) (leaf 44535523156043))) (.fork (.fork (.fork (leaf 4334095) (leaf 138001528610971)) (leaf 452368769771)) (.fork (leaf 56138415) (leaf 95119231787051)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 132506252353743)) (leaf 51407077454)) (.fork (.fork (leaf 54548973) (leaf 1049828770395719859609753681960)) (leaf 69823350956079))) (.fork (.fork (.fork (leaf 4440493) (leaf 140204578857083)) (leaf 470490374939)) (.fork (leaf 57285435) (leaf 100615582834823)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 102814874558491)) (leaf 57645927)) (.fork (.fork (leaf 4440571) (leaf 141304224751841)) (leaf 472235418401))) (.fork (.fork (.fork (leaf 4243797) (leaf 134702322065461)) (leaf 53286355050)) (.fork (.fork (leaf 54843921) (leaf 1084492905179650891422031331382)) (leaf 70926889607285)))) (.fork (.fork (.fork (.fork (leaf 689) (leaf 123709085573265)) (leaf 42414448713)) (.fork (.fork (leaf 4538833) (leaf 846815667870933741150711365654)) (leaf 52232775720983))) (.fork (.fork (.fork (leaf 4407687) (leaf 138004481728683)) (leaf 455724622579)) (.fork (leaf 56351433) (leaf 96211495673871))))) (.fork (.fork (.fork (.fork (.fork (leaf 625) (leaf 118207768879239)) (leaf 58384693)) (.fork (.fork (leaf 4489633) (leaf 792339655980340863884071403552)) (leaf 35737953558581))) (.fork (.fork (.fork (leaf 4292929) (leaf 136904835899593)) (leaf 443643552467)) (.fork (.fork (leaf 55433817) (leaf 1198399711211152762293703704676)) (leaf 87421711769627)))) (.fork (.fork (.fork (.fork (leaf 4227337) (leaf 130303739076653)) (leaf 47245819920)) (.fork (.fork (leaf 53942691) (leaf 990414902064898750246649135120)) (leaf 66524816023605))) (.fork (.fork (.fork (leaf 4424097) (leaf 139105067163771)) (leaf 464718308107)) (.fork (leaf 56924943) (leaf 99509627953203)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 105015240155183)) (leaf 58039191)) (.fork (.fork (leaf 4473241) (leaf 703197093815532109814848192524)) (leaf 476665144109))) (.fork (.fork (.fork (leaf 4276489) (leaf 135804250415303)) (leaf 437468783299)) (.fork (.fork (leaf 55073325) (leaf 1129071441200555326253214793800)) (leaf 72022507954179)))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 124801751244899)) (leaf 43756789853)) (.fork (.fork (leaf 5021876) (leaf 931005867666333557036501631032)) (leaf 59929625501773))) (.fork (.fork (.fork (leaf 4407775) (leaf 138005287166179)) (leaf 461496689413)) (.fork (leaf 56695539) (leaf 96218475782191))))) (.fork (.fork (.fork (.fork (.fork (leaf 647) (leaf 120407194820635)) (leaf 38655893521)) (.fork (.fork (leaf 4506083) (leaf 827006209981051255051862458382)) (leaf 44535523155985))) (.fork (.fork (.fork (leaf 4325661) (leaf 138001260109979)) (leaf 451160662759)) (.fork (.fork (leaf 55990941) (leaf 1257824460501553204927940493436)) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 132506252353681)) (leaf 50601672770)) (.fork (.fork (leaf 54516201) (leaf 1025081454921766890906921844766)) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4440461) (leaf 140204578660475)) (leaf 467805692693)) (.fork (leaf 57252663) (leaf 99517816021045))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 103915996995637)) (leaf 57842559)) (.fork (.fork (leaf 4456873) (leaf 673482905652448238364382052364)) (leaf 473846227747))) (.fork (.fork (.fork (leaf 4260183) (leaf 134705544077493)) (leaf 54494462076)) (.fork (.fork (leaf 54909465) (leaf 1084509830362490931464203714710)) (leaf 70927023825015)))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 123709622509721)) (leaf 43085619283)) (.fork (.fork (leaf 4555257) (leaf 851768033450251791294590943256)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4407731) (leaf 138005018534011)) (leaf 457335431929)) (.fork (leaf 56531679) (leaf 96214716899371))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 119311307448473)) (leaf 58384767)) (.fork (.fork (leaf 4497955) (leaf 822053844696854088489839919116)) (leaf 40133315338245))) (.fork (.fork (.fork (leaf 4309265) (leaf 137997098901595)) (leaf 445254361817)) (.fork (.fork (leaf 55810695) (leaf 1242968575382764907675556429942)) (leaf 89619258433539)))) (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 131403384741935)) (leaf 48453926946)) (.fork (.fork (leaf 54335955) (leaf 1010224360840251973481186525208)) (leaf 67626072694811))) (.fork (.fork (.fork (leaf 4424177) (leaf 140203907735727)) (leaf 466329117457)) (.fork (leaf 57088803) (leaf 99516339658901)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 109411541508227)) (leaf 58383297)) (.fork (.fork (leaf 4473271) (leaf 762606125262424593148619816980)) (leaf 478410187567))) (.fork (.fork (.fork (leaf 4276585) (leaf 136903762026649)) (leaf 442032743119)) (.fork (.fork (leaf 55253571) (leaf 1183547452611514839356069757022)) (leaf 83022725570691)))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 128108474212521)) (leaf 45501833335)) (.fork (.fork (leaf 53582199) (leaf 965653078595662189055595044870)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4407803) (leaf 139104933028021)) (leaf 463107498759)) (.fork (leaf 56859399) (leaf 97318524280879))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 122610110881991)) (leaf 41206341687)) (.fork (.fork (leaf 4522489) (leaf 841863303177095435342177665044)) (leaf 48933703852041))) (.fork (.fork (.fork (leaf 4342101) (leaf 138003542139035)) (leaf 452637237995)) (.fork (leaf 56171187) (leaf 96210421866511)))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 132507057823917)) (leaf 51944013910)) (.fork (.fork (leaf 54680061) (leaf 1059748007188411278803332268172)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4440517) (leaf 140204578889951)) (leaf 470758843163)) (.fork (leaf 57449295) (leaf 101716972740661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 101717107974297)) (leaf 57629541)) (.fork (.fork (leaf 4440549) (leaf 141304224686305)) (leaf 472101184289))) (.fork (.fork (.fork (leaf 4243789) (leaf 133606435217507)) (leaf 52883652708)) (.fork (.fork (leaf 54729219) (leaf 1079557465668652625655670014100)) (leaf 70926889607277)))) (.fork (.fork (.fork (.fork (leaf 681) (leaf 123705863954585)) (leaf 42280214599)) (.fork (.fork (leaf 4538825) (leaf 841863304062557166928214392852)) (leaf 52232641372183))) (.fork (.fork (.fork (leaf 4366867) (leaf 138004481663099)) (leaf 455590388467)) (.fork (leaf 56335047) (leaf 96210556149775))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 117110136316053)) (leaf 58384685)) (.fork (.fork (leaf 4489631) (leaf 767577834835439091427274276902)) (leaf 35737416622125))) (.fork (.fork (.fork (leaf 4292893) (leaf 136904835899561)) (leaf 443509318355)) (.fork (.fork (leaf 55417431) (leaf 1193447346517305449837751713954)) (leaf 87421443301511)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 130303738880045)) (leaf 46843117578)) (.fork (.fork (leaf 53926305) (leaf 990414902064831194602836918288)) (leaf 65428391780451))) (.fork (.fork (.fork (leaf 4424089) (leaf 139105067032699)) (leaf 464584073995)) (.fork (leaf 56908557) (leaf 97318524526761)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 105015105904687)) (leaf 58022805)) (.fork (.fork (leaf 4465183) (leaf 698225385127853240133640929290)) (leaf 475457037097))) (.fork (.fork (.fork (leaf 4268551) (leaf 135802505322675)) (leaf 437334549187)) (.fork (.fork (leaf 55056939) (leaf 1124119076801887445821395845190)) (leaf 72020360470531)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 124801482793059)) (leaf 43488321625)) (.fork (.fork (leaf 5021748) (leaf 926053502972490749277473783862)) (leaf 59929625469003))) (.fork (.fork (.fork (leaf 4407751) (leaf 138005152948451)) (leaf 460288582399)) (.fork (leaf 56679153) (leaf 96217938911367))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 120407060602907)) (leaf 38521659407)) (.fork (.fork (leaf 4506055) (leaf 822053845287203943693542785036)) (leaf 44535120453641))) (.fork (.fork (.fork (leaf 4325659) (leaf 138001260044443)) (leaf 451026428647)) (.fork (.fork (leaf 55974555) (leaf 1252872095844639916863203786938)) (leaf 95115071037483)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 132505178546321)) (leaf 50064736314)) (.fork (.fork (leaf 54499815) (leaf 1020129090227928585098253926428)) (leaf 68725718491165))) (.fork (.fork (.fork (leaf 4432411) (leaf 140204578398331)) (leaf 467671458581)) (.fork (leaf 57236277) (leaf 99517815234611))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 103915996946589)) (leaf 57826173)) (.fork (.fork (leaf 4456857) (leaf 668530540958528860065840054278)) (leaf 473711993635))) (.fork (.fork (.fork (leaf 4260161) (leaf 134702859460661)) (leaf 54225993848)) (.fork (.fork (leaf 54893079) (leaf 1084509830362490931464203583542)) (leaf 70927023824991)))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 123709622493337)) (leaf 42951385169)) (.fork (.fork (leaf 4555189) (leaf 846815668756404478836625522758)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4407727) (leaf 138005018271867)) (leaf 457201197817)) (.fork (leaf 56515293) (leaf 96214716899343))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 119310502125765)) (leaf 58384725)) (.fork (.fork (leaf 4489725) (leaf 817101480593356630685620125706)) (leaf 37933755179011))) (.fork (.fork (.fork (leaf 4301323) (leaf 136905775554777)) (leaf 445120127705)) (.fork (.fork (leaf 55794309) (leaf 1228113899115955198962762645616)) (leaf 88521357598865)))) (.fork (.fork (.fork (.fork (leaf 4227373) (leaf 130307766132963)) (leaf 48185458718)) (.fork (.fork (leaf 54319569) (leaf 1010224360840220446634527490072)) (leaf 67626072629275))) (.fork (.fork (.fork (leaf 4424117) (leaf 140202833862815)) (leaf 466194883345)) (.fork (leaf 57072417) (leaf 99513654517813)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 109411004637315)) (leaf 58219437)) (.fork (.fork (leaf 4473269) (leaf 757673105447744466510940487698)) (leaf 478275953455))) (.fork (.fork (.fork (leaf 4276565) (leaf 136903761928345)) (leaf 441898509007)) (.fork (.fork (leaf 55237185) (leaf 1158785629363652716749034520660)) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 127008827564131)) (leaf 44964896879)) (.fork (.fork (leaf 53565813) (leaf 950815326183454880137596502112)) (leaf 62127843418185))) (.fork (.fork (.fork (leaf 4407799) (leaf 139104664461493)) (leaf 461899391749)) (.fork (leaf 56744697) (leaf 97318390243373))))) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 122609573945543)) (leaf 40669405231)) (.fork (.fork (leaf 4522423) (leaf 836910939368709853920291733522)) (leaf 48933166964745))) (.fork (.fork (.fork (leaf 4342043) (leaf 138003407855771)) (leaf 452503003883)) (.fork (leaf 56154801) (leaf 95119232573485)))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 132506789388457)) (leaf 51809779796)) (.fork (.fork (leaf 54663675) (leaf 1049843277800703140339202981928)) (leaf 69825364418639))) (.fork (.fork (.fork (leaf 4440501) (leaf 140204578889919)) (leaf 470624609051)) (.fork (leaf 57432909) (leaf 100617059360903)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 102815008776219)) (leaf 57662313)) (.fork (.fork (leaf 4440573) (leaf 141304358969585)) (leaf 472369652513))) (.fork (.fork (.fork (leaf 4260113) (leaf 134702322327605)) (leaf 53689057392)) (.fork (.fork (leaf 54860307) (leaf 1084509830141125496230477217846)) (leaf 70927023743041)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 123709622067353)) (leaf 42548682827)) (.fork (.fork (leaf 4538837) (leaf 846815668756404478286534066198)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4407707) (leaf 138004616012003)) (leaf 455858856691)) (.fork (leaf 56367819) (leaf 96211495673895))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 118210990497927)) (leaf 58384705)) (.fork (.fork (leaf 4489697) (leaf 792339658304644127970357018656)) (leaf 35738221977645))) (.fork (.fork (.fork (leaf 4292987) (leaf 136905372803301)) (leaf 443777786579)) (.fork (.fork (leaf 55450203) (leaf 1223161534459014884902752075886)) (leaf 88521223381137)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 130303739125805)) (leaf 47380054034)) (.fork (.fork (leaf 53959077) (leaf 1010214688548219814063071363096)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4424105) (leaf 139105067229307)) (leaf 464852542219)) (.fork (leaf 57039645) (leaf 99509896388659)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 105015642808479)) (leaf 58186665)) (.fork (.fork (leaf 4473257) (leaf 742796666782183246296282071052)) (leaf 476799378221))) (.fork (.fork (.fork (leaf 4276531) (leaf 135804653068487)) (leaf 440421933773)) (.fork (.fork (leaf 55089711) (leaf 1129071441495703231432567619656)) (leaf 76425118900227)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 124802288115811)) (leaf 43891023967)) (.fork (.fork (leaf 53002939) (leaf 935920755438411884356153589818)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4407779) (leaf 139100905971885)) (leaf 461630923525)) (.fork (leaf 56711925) (leaf 96218610196615))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 120409073868827)) (leaf 39058595863)) (.fork (.fork (leaf 4522393) (leaf 827006209981051255601953816590)) (leaf 44535523156041))) (.fork (.fork (.fork (leaf 4325697) (leaf 138001394393243)) (leaf 451294896871)) (.fork (.fork (leaf 56007327) (leaf 2431034422976244434814670925645829369170640906)) (leaf 95118829920301)))) (.fork (.fork (.fork (.fork (leaf 4227457) (leaf 132506252353737)) (leaf 51004375112)) (.fork (.fork (leaf 54532587) (leaf 1030033819615609698666218127392)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4440477) (leaf 140204578791547)) (leaf 470356140827)) (.fork (leaf 57269049) (leaf 99517816152117))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 105014166282395)) (leaf 57990033)) (.fork (.fork (leaf 4456887) (leaf 688339998553290462583100424198)) (leaf 473980461859))) (.fork (.fork (.fork (leaf 4260199) (leaf 134705544192197)) (leaf 54628696190)) (.fork (.fork (leaf 55024167) (leaf 1104319288916514748262704726078)) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 123709890928797)) (leaf 43219853397)) (.fork (.fork (leaf 4563499) (leaf 886434585716887172541300916262)) (leaf 57729796874249))) (.fork (.fork (.fork (leaf 4407735) (leaf 138005018599603)) (leaf 460020114175)) (.fork (leaf 56548065) (leaf 96214717030447))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 119311441764505)) (leaf 58399683)) (.fork (.fork (leaf 4505991) (leaf 822053845287149898848545570828)) (leaf 43433863553039))) (.fork (.fork (.fork (leaf 4309323) (leaf 137997233119323)) (leaf 445388595929)) (.fork (.fork (leaf 55827081) (leaf 1247920940039696207939779362936)) (leaf 91818818592899)))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 131405666967751)) (leaf 48856629288)) (.fork (.fork (leaf 54352341) (leaf 1010224360840251973481320742936)) (leaf 67626206978075))) (.fork (.fork (.fork (leaf 4424185) (leaf 140204444672183)) (leaf 467402990357)) (.fork (leaf 57105189) (leaf 99516876496949)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 113811198697607)) (leaf 58384657)) (.fork (.fork (leaf 4489617) (leaf 767577832769376733023948816406)) (leaf 11545476112387))) (.fork (.fork (.fork (leaf 4276601) (leaf 136904298930329)) (leaf 442166977231)) (.fork (.fork (leaf 55269957) (leaf 1188490447982663666200514658400)) (leaf 85218258296859)))) (.fork (.fork (.fork (.fork (leaf 4211063) (leaf 129207986053219)) (leaf 45636067449)) (.fork (.fork (leaf 53746059) (leaf 980510172086854270676569718796)) (leaf 65424633258007))) (.fork (.fork (.fork (leaf 4424077) (leaf 139105066262651)) (leaf 463241732871)) (.fork (leaf 56875785) (leaf 97318524477487))))) (.fork (.fork (.fork (.fork (.fork (leaf 671) (leaf 123705863905425)) (leaf 41743278143)) (.fork (.fork (leaf 4530727) (leaf 841863304062539150880236142612)) (leaf 48934106603603))) (.fork (.fork (.fork (leaf 4358453) (leaf 138003676356763)) (leaf 452771472107)) (.fork (leaf 56187573) (leaf 96210421899279)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 132507192074449)) (leaf 52212482138)) (.fork (.fork (leaf 54696447) (leaf 1064700371882249584611865968782)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4440533) (leaf 140204578889967)) (leaf 470893077275)) (.fork (leaf 57465681) (leaf 101716973658265))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x78c17581d90502073c16c81bd05a206d40d682cb058a069415e8193031205fc0ba816d05560a94137829d0b76039c08b813101e604b409f80c5018e033c06d811f026e04f42ae858704ba175411a832d04ee1084213844904f216b42b58335065e097c25084870a1a16bc0568261017202dc29445c9800e004c22984550b8a07e40f682f503ee0a0c17e845f05091756000800b0006003c0038013071e0e4422d83970736005c131826702ae08c40b085bf02ba0e8414a85710522170c13281f703da0bac140843f0ade127c22685ac8b9f00040058009002a000c007800700260014008838f07220e4c1ca832308aa0e5c1cd83ad0832005c11d8025004e0544131826704da09d413d828902ae0564149815b02be011c118824102a608bc193837906fa12c425785cf04d60a6c151816b02e605f40c381910ba2073c16c81bd036a06b416281a50ba6064c159818904e205fc1fc817502da0aac152826f053a0f8c0b085bb02ba039c098829501e604fc14880c5018e033c09b8585082212e42ae827304860aec0d182c303560b2c0d981bb05a20b5c0e682df03ae07840f581f50baa09942e483a10ae2138c261828d050a0c6417d821304060c34185820504220c4417e831703ee08740f6822705d614941408365087e0a2c24f856e8bab0014191801b046a0cb413b8421084e09e413e8335065e0dec286853700ce01e402b45d38002002c00480150006003c0038013072a115420c827504f60a24023822f03360af40d1827305861384260843703560a34142827f03660c640dd821305ae0c340e6820505ca0bf40f181f703d917460048015000e004c22a8289008e08bc2e281f903de07940ec82e703c609fc0f684e3098607dc146828506320bf4109830d0409173e000800b0006003c0028011071e0e441c9839506460e5c1cd83ad0832005c013826304ce09b413a827b02ae0564149815b02be058c15082310b8a07e40f781e507a60e8c203843504e609fc17381cf05b206f40da81ad058a069415e8193031205fc0ba85cd082a0f8c1f0826f05520aac0b982a302fa05940c3816103220acc0ae82bb04e20a540d1858505220b0c09d826503560b2c09f832d036604bc13b81bb05a21574210842705ae090c13c82df066a0cbc13e850d06f6019c29b807900ad1736000800b000e004c1c7839107260e5422d839707360eb420c8017004e098c133826d04ea09ec0ab81590526056c0af8163054208c42e281f903de172c151816502c2057414a82910b9a173c2dd826f055205cc0be818703220acc15d82710346161416180cf023a04ec0d580f3025a04fc0d980e3024604bc09981bb0aba0b5c12181cd05ca0bb414084430aea15bc21e84510892164a2e7c0010016001c009838f07220e4c1ca845b072e0e6c1d68419002e009c131826704da09d413d815702b20a4c0ad815f02c60a840b4817102f6061411885c503f207bc073813101e604fc06280c9019e034c09b855d0b0a090c13882b10576068c16181ab036606ec16b81cd05ca0bb414084430aea15bc21e84510892164a2e6c0010016003c0038013071e0e441c9839508b60e5c1cd83ad0832005c013826304ce09b413a827b02ae0564149815b02be058c150816902e205ec0c282310b8a07e40f78417081e09c415882b30576061c0d1817d058605cc0d582cb055206cc13781bb0b760b5c073811702620734079812d027e0b9406280d3023e04dc176855d0ade0a041218449089a09dc2c9832d04ca11142b245cb82d60aac0b9826f02fa16ec0c380e7056603cc13880cf082e16122e2c009002a001c00984550512011c117821b042a0c3c10381ff05fe1714102828509620c34272828d0632084a2e4c0010016002400a8003001e001c0098011071e0e441ca8455072e0e6c20c8017047600940a8826304ce09d413d828902ae0564149815b008e08c41208155045e086c10a830f040e09ac14e8161052e0574134829507da1014148827304ca0f841e883a70b7e038408f80f3025a032c0688115022e159c1fc85b9057e069c16381af036e06fc16d81d103b607940f781f905fe171414284f106f21324262858f0afd171e000800b00120054001800f000e004c1ca8455083209d413d8289008e05b40ba817f0312064c0cd81a3058606ac0d981bb05ae07340eb81e103d607d42e3819d057e069413982c509c213cc2608437035a0a3c14281b5063a0bec0de820305b20c2c0e7821105ce0c5c13f84ad0519171e0ca82b5031609c40c083f902ee161415680cf04de03cc07385ba8b8b002400a8007002611541448047045e086c10a830f040e07fc17f8205050a0c3427b8213051e0c7410c45c380120054003801308aa0a2402384f509860a3c142831d05fa0864102821306191706008823b02a2055420583ed0b0516fe000800b00220e3c1c883970736005c131826702ae0564149815b0462058414b815d04d20a541488265076a0e9c2b045bd8002002c001800f07260eb413682ab055a05d4152817f053a06241358193080e0af413945bb8022005c11d8151046205541f883ff07ae15e22dcc001001600441c7839107260e5c1cd83ad002e08ec0a8826304ce09b40ab81590526056c0af823102aa0e8c1fc83b104d609c414d82b5054606240bf8175055609bc1f883ff0af1) (ReplayFast.packedGroup 5 0x5f40b2818702c20a5c0c882b302ba09a415d8271052a0e7c0d18585052209fc16180cf04ca06ac16580f3065a06cc071827703760b5c0e682e505da0a0422184490add172e000800b0006003c1c7839107260e5c1cd83ad04c6099c136815702b20a4c0ad85cb0b9a0a8c13f8165073e0a5c13445d58002002c008838f07220e4c1cb839b075a098c133826d02ae0564149815b02be09ac14d82a302d605cc0be8187032217542dc827107f2161406780f301ce172413982bd032606240bf8175055609bc1f185ba8b9300040058009002a000c0078011071e0e441ca839707361064131826704ea09ec144815702b20a4c0ad804709e610dc202828f063a0864109830d040a17240f185c707c609bc15585bd02ea0a5c0bf826903120e7c0c9827f03360b940d181cd05860b5c0d581bb0365171e000800b0006003c1c7839107260e541cb839b075a1064131826704da09d413d815702b20a4c0ad85c503f207bc0f281db03a20b6c0df81b7035e0b1c0d385c70b760a94137829d05560a5c0ba826902fe0e7c0c4827f03260b940cd81cd03460b5c16181bb036606aa2dcc0010016002400a8003001e0e3c1c88393072a0e5c1cd83ad0832098c133826d04ea09ec144815702b20a4c0ad804705660ad40cd82bd0312068c139817f058613cc21b840502ea06ac147816d03660c7415281bb04320a7416b8213052e07341868269040a0e7c2e4827f03c60b922e1c009002a0a24023822f0b8a07e40f781e503b20b9c0f181ed0b9207dc10285c3061a09fc10984ad04320c6418e828d0a020a3a2eac0010016002400a8003001e001c009801107260e5422d839707360eb420c80170476008c012815104da09d413d8231048205542e281f903de07940ed81d105b606fc0db81af058e069c11f8411082a12e413982bf0576068c16181ab036606ec16b81cd03ae17541fc841d0b7209c4073810d022e052415982b501e6044c096814f057a062406380d101ae03ec08f8143034a05fc2c782c502ea13dc27a81ad059a05b42d18571036a0a9422c83a10b8206f414e85bf0922123c16c832d039e09dc0ec859705da112414045d58002002c0048015001e0e541cb839b0832005c11d802502a209d413d8231048205542e281f903de175413882b3056a0af40c481a502fe0b140ba81ad055606d413781bd0b760b640738131039e03cc09f81d9018e034409b82ed0b1e0a0427a857107da11042b345d58002002c0038013000a0e4c1ca832308b60eb420c8017003608ec0128041008601140a8826d04ea09ec1448047046209040a98155064e13a4147831d0432084c18682050b92)) (q (ReplayFast.packedGroup 3 0xe6c1d6841904760544131826704da09d413d815702b20a4c0ad815f02c60a840aa840307fe09c413782a902e605f40c382b30b8612c425785d10ba6073c0d282d9058a06f40da81ac8b8700040058003001e0e5420c827504f6170c0e782d9037a06d40d682c5034a067415e85b904e6101c13545c58002002c001800f00220e3c1c88393072a0e5c1cd83ad0832005c131826704da09d413d815702b20a4c0ad815f02c60a8411885c503f207bc2e785c3039e0b640de81b5035a0b140d2819d032a062c0c081770baa0f4c1d18407086a0e9413982bd032606240bf81750b9610541f183e104de0aa415581730546) (q (ReplayFast.packedGroup 2 0x14c291851f06c208dc28845b98002002c0048015071e0e441c98395072e0e6c1d6841904c6099c136827504f6055c0ac829302b6057c0b182a10b7217141eb83fb04de09c4154817302fa061c15985c3096212bc2e885d3039e069416c82c5037a06d40d645b98002002c0048015071e0e441c98395072e) (ReplayFast.packedGroup 1 0x1001600141c88323003a08ec010802502a209040a983270b720c94194823d068e149403780790096))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x4000000100000000480000200008000040081001020020404810141001260 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000100000000480000200008000040081001020020404810141001260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x16ee000800b001e001c009801108b60eb420c801704760544118815507da175c07580fb023603cc089812d01ae042c09585a30ace136421c85b48b7f00040058007002600441ca84530832005c13a82310b960ad40d28189058a05fc0d68175036a0aac0de826f038a0f8c1eb81cd0af20b9409881e305da04fc0f682f5050204f40fb82830b7e0a2c24f84a30b5d16f6000800b001200540018007002600441ca84530832005c11d815104ea0a24118815507f20fec2f084df0a02138c26b85bd06de12bc1b6836b0b760a3c10e831b0432085c1098211061a0c2c102820305fa0bec0fb81f503da174c17881e303c20a0c0ec81d709b2073c0e681c7038a06fc0de81b7036a06bc0d682c7058a069c0d282bf032a062c0c081770baa09bc1f185db0af2104c073858501e6033a2dec00100160024001800700260014008838f07220c7c195832308aa116c1cb839b002e08ec0128039008a054414482310482054c0aa83270642144c13f804d00f6028405d82e300f2024c05580c303c201940358073011a023c04c80c103d614242ab81f506f20df417d85250a52080c1f5836504c20e341c5830b0b7a171c29f854106a20cec12a854f0782145c23085b501e204ac079812d019e046c2c285d7082e16da2f0c0010016002400a8003000e004c002838f07220e5419584550832005c13a8289046217440d282c5035a06d40de81c5039a075c0f081eb03ea0bec101830b042217842f180f301c603ac2e1810f022604142d984f10bba144c02680bb00f2030c0328071018214242ab85b906ea0ddc29945dd80120054001836f095a0db41b5828d0b76087418b45c38002002c00a8005071e0e4419183970736005c11d8023004a0544118824102a6055419385850b8613ec11f84170bba177c29283110b6e0d941f685d7051612ac2b545e3802a033c06e85850b8613ec2d945e18002002c00480150006003c003801300220e3c1c88393072a116c1cb839b075a106400b80270052098c133826d04ea0a240ab81590526056c11884f5086210cc21a85dd0a2609a41358213009a0a5c1868079053a081403282a505fa14240fb824503da078c17581d90502073c0e381bf036e06bc16381a7057e06540c5818102ee05bc15682a704de0a7c1f185790532039c08b813102ba03cc096813f052a031406780d3023e04dc148858504ca104421f85650aba15bc2228243089a164a2e8c0010016000c0078011071e0e441c9839707360eb400b826304ce09b40ab81590526056c118819d057a06540c9818b031206040bf817702ea17540b6826f054a0f8c2bc80e701e6033c2c285c3082e17441358433053a0a5c13445df80120054001836f095a12bc1b6836b051a0a3c2dd831b062917760048015008e08bc10c8319063a0a34258828e8bb70004005800f00220e5c1cd801704760544118815507c615e4073810d026203cc089813f018e033c07c81370b0a105c2b8840b07da15f41d485668bb30014191823b004a05441208153064e0c9419485248baf004411d815102aa102c1f685828bab00040058393075a09b415582ad02ea0a940bf85c5031209cc15e81928ba7001c009845308aa07ac17981f505060bec22f82848b770004002831f0656005c11d81510462054c0aa8225045208ac298852d0a820d742dc83eb0a1216ec04a80ab0151174600a8011002e08c40ce85cb032a09c40c583f907f606040bb85cf04e60af40c9818902fe05d4155826f07c615e407380f3019e03742c284fb0b65173e000800b002a003c0088393075a005c1368231097217142c282a5019e0ab4079826f01ce0f8c2bc45cd8002002c0048015072a106413a84c3098209fc13982e30576072c0d181c3058606ec0d981aa8b9700040058393075a09b415a82b303120af40bf827302ea17140b682a48b9300040058003001e0e3c1c883970736098c133815702b20a4c0ad815f02ca0a6c14b826b074a09a22e3c0070026114c11d815102aa136c26e828305160bcc2df81f68b8b00040058003001e0e3c1c883970736098c133815702b20a4c0ad8405080e09a4135829d052d170e1fc85868b83001c009845308aa07fc17e81f9050a0bd422f82828b7f002400a8007002611541448047045e086c188831306320c34146820509ca0bf414245bd8002002c1c88395006200d4126853b04a20cfc1a585488b73000400580090006001c0098005071e0e441ca831f06560c8c22a845b047600c40a8815302aa0c9c190833d069e0d6c19985b906da0934289804d00f6028405d8079012602ac061806b00da01cc03b808f0132030429d85bb07d6150c1aa83750a2e155c1e083cd0702153a2ddc0010012001418f83230476009402281510482054c19383210a4e149428e826106f20e141b3855a8b7300040058003000a0e3c1c8831f06560c8c11d802502a209040a98155064e0c842dc8513009a01e403580730a7a14fc1aa83eb0a2e0f2429245b98002002400a8003000e004c002831f06560c8c22d823b004a00d402081510482054c193836f06e212b4257853d00e6021405e80790126030c02d805d00be024405f85b906ca0c942dd8529079e0f1c2a7825d0aa609442a245bb808a09842ad45b98002001418f83230476009402281510482054c19383210a4e147413083670ab5) (ReplayFast.packedGroup 6 0x150429e827106160d7412583eb04a60fe418182870a4e15ac13081150b5604b409445cb8002002c0048015072a106413a8289008e0bec17e820303ee0c2c179821103c20c5c0eb831d039a0a3c0e284f3037a09cc0da82bd035a0b140d245db8002002c0048015000e004c1ca8455083209d414480470a021394270828f050a09cc18e82bd0432069410982c5061a06b410281b505fa06f40fb81c505e607340f081d68ba300040058009002a001c009839508aa106413a8289008e174428084e509c20a3c1428273063a0864109830d040a0bf40fb81ed03c607640e781c7037e06dc0d782c7034e0afc0ca818b030205dc2ed83d707f609bc13882ab056a05d40c4817e8bb70004005800f000e004c0088395063e0cac22d839707360eb420c8017047600dc0a88275051208c40aa85db04e2172c15a81a503120b140bf81ad02ea06d415581bd04de07141f18579039a039c086813103ae03cc089813f03c20bac06380d701f604dc2e982810b46080c26d830b0bae08442b882170746110c18d856f0456094c29e45db8002002c0038013000a0e5418f832b0646114c20c823b0046009401b815104ea0a24120815302aa0c9c1fc85db04de17540d282c5035a06d40de81c5039a075c0f082eb05e6174c140828304060c1426d830b04220c4410b831b044e08a411585310a8214f41ae836707d6094c143828b0a4a140c253823f0b5e161407780f3019d176e000800b000e004c008845b075a106400b823107c615e407380f3019e035c2c285a3082613642ed45d18002002c0048015000e004c1ca8453083209d41448047045e0a3418c8213061a08140ff81f90ba2131c27b84c108be1314147827305060c7417a831703c608440ec830b039e080c0e381fd037e07dc0db82f3035e078416381d7034e073415f81c5032a06f40c581b5030206b40bb82c5034a172c2ea827104de0fe41fd85da8ba300040058009002a001c009839508aa106413a8289008e0a1417e81f703da078c0ec81cf038e06fc0db81af058e069c2e884f3051e0c7418b82110616080c2e981e103ae07340e281bd036a06b416281a5033a172c0ca827103160fe41fd818102ee173a2e8c273057e17441eb83fb04de09c415582b502ea06240bf45d18ba209c41fc85e28ba300040058015000a00441ca831f0656106400b823b005e054413a82890462054c2e582b5034a0624162817f035a05d40da82ab037a09bc0e283e3039a15e40eb80e7022e0784079812d0ba603740948203060a16cc185821106220c5c10e8229045614c4296854108c20d741258367050e0a2c28384ed0b55178e000800b000e004c0028395063e0cac2298419047600dc0a882750512011c0a981550bc6174407981a501de0b140d681b5037a07140e681d703c20bcc2e9828304060c14185821106220c5c10e831d045208ac14785310a8214f41ae848506ce094c143828b0a0e129c2d745c78002002c00480150006003c0038013000a00441c7839107260e541918455072e0e6c1d68419002e08ec012804502a2098c133826d04ea0a240ab81590526056c02382310482054c11783270a26013403d80b3017601e404980b9018601bc038807300ea022405780c10b8e16f42ab828d06f20c64294821304c20e1c186820503fe07e42dd85c3097a12fc2618433086a10dc142826904d609cc17e8297057607dc14e81a303da0a9416181e302da06ac0ec81750366073c0bf81bb038e06240e181bf0326072c0db82bd03aa06bc0d281df058e0b140f481a7035a0b340f982bf036a0be40ca82b5037a08040c58271038a0c240c083f907f6073410781770a1e075c15685e103c20bac137832d0ba60a041f1857904ee0c1408b8449050e04b423b81270b41170e0048015000e004c229827f0b86131c260845f098a173414181e105e607dc2df819305660624138817f07f20fec0ba85db055609ba2e1c0010016001c009839508aa106413a828505fa07dc0f681e305ca07340e281bd036a06b416281a5033a172c0ca827103160fe41fd81810ba205dc2e782728b7700040058007002600441ca8453083208ec0a8827502aa0fc422c826f05060bd40f185bb039a07140de81b5035a0b140d2819d0baa06540bb818b030116ee0048015000e004c22a81d705ca078413f82f3098607dc17e82848b7b00040058007002600141c7839506561154015837506ee14cc2988339048e14aa2dfc0010016002400a800700260e5422a841904ea0bf42e0828503c613041728273039a0af40e281a5037a0b140da81ac8b8f00040058009002a001c009800500220e54191845308aa106411d8025008a054413a8289008e09040a98155045e0c9c10d8215061e081c26f84e509c6138426b8557050a09fc139837905fe0b8415d85250a5207e40ef81a307d60d9413081ef03d20b0c0f281f303560b9c17c81b3039e08040dd81c70612070c0df820f039606dc17181af03c20b1c0f581a703ea0afc17d81950406062c18581810b8e05dc2df83f108b209bc14185d505ea06940f182c505ca06b40e681b5038a06f22dfc0010016001c0098011071e0e4418f832b08b60e5c1cd83ad083200dc01c85bf04e20fe41fd850f0b7a0cb42dd85b7082e1614067810f01e6044c07881010b4613642da82550a82150c129833f0a99)) (q (ReplayFast.packedGroup 4 0x73c0ec81e303da07dc2e08205061a084c1898219051608741b382250a391766000800b07260e541d6841904760544136827502aa17642de85c9054605ac0b9817d030e06440cc81a1058206a40d881b9038207242e3840307fe09c413782ab02ea05fc0c482b5033e0afc15b8273031617140c082a502ee0ab22dec00100160024001800f000e004c0028391072a0c7c195832308aa08ec012803102a209040a98155064e0e7c1d083410a2a01a403e80a3016a01e404980ab0172015402c80610116026c05885bd0aae0de429283eb0a82150c126833f0a75171e000800b07260eb413685d90b92171c15145d98002002c1c8801d047600840a88153064a0ca411e83470bb201bc03c804b00a6148c28f8361046e14422e3c0010016002400a8003001e001c009800500220e5418f832b0646114c22a8419002e08ec012802f006e01140a882750512011c118824102a6055411783270b8e10c41b784ad095e0db41b585d107e211641ed846507de09bc14182ab02ea05fc0c481930336068c16181ab036606ec0e181cb03aa077c17881f503f60804184820f0bb60a3418c831504260c3410281ff03f20bd40f181d9039e071c0df81b7035e0b1c0d385cb050a132427b84c1051e09cc18e831b057e0c5c113822904560ad410885310a5a) (q (ReplayFast.packedGroup 1 0x54c0aa822f064e0c8410d85bd0b920a8c0b5817302fa061c0c8819903420b040d481b1037207040e485c709320ff42ec81a7058e06bc0db81bf038e) (ReplayFast.packedGroup 0 0x1001600141c98395063e0eb420c823b02a209b413a8289008e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x4000000101000000480000200008000040081002020020404810141001260 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000101000000480000200008000040081002020020404810141001260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x3c003801300220e5422983970736106400b823b02a209d414480470462054c0aa822f0846086c2e281f903de07940f682f50b7207dc1418205091a116418682130626086410e82270b8e0d94145849d0b9e0e8c1fc83b104d609c42ec817502fe062415a85d101d603ec0a580f30226053c063810b021a051c2b685bf04de17540d382c7035e06dc0df81c7039e076417382ed050211042ed827f0ae212bc2e145db802a003c11d815102aa108c25e84bb0b3517560cf85d48b7f004400b823107c615e22ecc001001600441c7839107260e5c1cd83ad002e08ec0a8826304ce09b40ab81590526056c1188155084605b415582a504de0a741f182970af209a4086840b022603ec2c145cf800a004400b823b02a208c40aa84230b9e15ac138810b026e0acc2ec8113027e062407d813102fe160c0ba8409055609bc1eb85788ba700040058395083209d40f181d9039e071c0df81b7035e0b1c0d3819f0ba609bc2e582ad04e605dc15f8181032a062a2e7c00700260044229823b02a20a240238155045e086c2e281f905ea16e41418205091a116418682130626086418c821d063a089411385bf0b9d176600380130022114c00b823b02a20a24023823102a605541178423043617140fc82b50bae0bd42dc8283040a116418685d104260c4c07d82190226087408582270ad6171c24e83650515175e000800b072a106413a81e303b2073c0e381bf036e06bc16381a7033e17542e9826e8ba300040058009002a003c003801300220e5422984190476054413a8289008e055411784230b8a07e40f781e505ea16e41418205091a0c342c18213096e135c10c831904e60a3418e82bf096212b40d3828f058e13d40d7827f036e0b9c0df81cf038d171e0028323047600940a8824102a60c9c29283790792171a2e7c00100120014008831f064608ec01281510482054c0aa83270642108c1fd85850b82033c24e80f3051603ac1b285830a3a149c26b8385051916fe0048015000a004419180170476008c012804502a208c4120815302aa0c9c211823f0a4a14a41b28261051612742b5810b0282044c0a780fb029a160c2d884d709f60a34258828e8b8b002400a8007002611541448047045e086c10a830f040e07fc17f85c5040a0a14258830d09ca0a3418c82128b7700040058393072a0eb420c823b02a209b413a815503c607640e781c7037e06dc0d782c7034e067c2dd826b0b7e05d40bf81890326174c13785d504e2100c1fc83fb0b9609cc15f85c9032a10540c5818102ee0ab4152829d0b9e038408f80f3025a033c08a85d08b9700040058015001e0e4c1d6826d097216f42e582a503160ab40c081768bab00040058393075a09b415b82b503160afc0c0827302ee16f415682a48ba700040058009002a003c00380130022116c1d68419002e08ec0a8823102aa108c1f883e307fe0f5c2bc80e7021a04c40798113027e033c06b80fb026e17441fc8271056a0afc13984b70982160c24685a28ba300040058015001e0e5420c80170476054413a823102aa108c2b3856b088e0a0417581d7039a07140de81b5035a0b140d2819d057a0ad41398271097216122e7c001001600441c78391072e0e6c00b826304ce055c0ac829302b608c40b0829702ba09a414a829104ca0f441d383b50ac116fe000800b00220e3c1c88393072e0e6c1d6801704760544131826704da055c0ac829302b608c40aa816d05560a94137829d07e20f8c1ff83d70af2058414b811702ba09a40968295023e0a4413283d1074e0ed42b045bb8002002c001800f071e0e441cb839b04c6099c0ab81590526056c1d18407074a09cc13482bf052e16ec13785bf0556105c0ba827102fe0ad40c445bb8002002c0078011071e0e441c9839707360eb400b823b02a2098c133826d02ae08c40aa842307e20f8c1ff83d70af2039c09880f3027e033c09b8567081e0eac2c2826504e20a4415a8295031205740bf85bb02ea05b415245cd8002002c001800f071e0e441cb839b04c6099c0ab81590526056c0af816505360a5c13583a504d1172e000800b072a106413a8195056e067413881a50b820b1422581ad050206d417581bd03ae07340e245c98002002c1ca841904ea0afc15e82b5034a09c416285c1035a112c0da8281037a0bac0e281d7039916fe000800b0006003c1c7839107260e541cb839b075a1064131826704da09d40ab81590526056c20383a504e609a414b816505460aac0ba817f0312064c2df82bd0896069414082c505d606b40eb81b5039a07140de45c7801200540028323047600940a880470482054c11783270642086418c821d063a088c113828f0a2e149c2808383051917160048015000e004c22a8289008e08bc10d8215061e081c0ff82ff040a0a1418684f704260a3c18e82188b87002400a800700261154144804709e613041478285063a0bf410c820504260c322e0c0170476054411881550846100c1fc83fb0ad6161407180f3019d16fe001800f002e08ec0a8823102aa108c1d1840704e60afc15a827108060fec2b5858501c603cc06745bd8002002c001800f071e0e441cb839b04c6099c0ab81590526056c202840704d209ac14e82968b77000c0078167053a0a6413583a504d116e6003801308a611540f682f503ee0a0c17e845f0509) (ReplayFast.packedGroup 5 0x40058003001e0e3c1c88393072a0e5c1cd83ad0832098c133826d04ea055c0ac829302b6057c15d82bd03460acc1618187035605f40d98173037605ac0e182a303960a6c171826b086a09fa2ddc015000e004c22d8017047601040a8823102aa108c1fc85870b0a15ac27d825d093a10bc2d645d78002002c001800f071e0e441c98395072e0e6c1d6841904c6099c136827502ae0564149815b02be058c15082a9055605cc151817d0536061c1358191080e10d4139827f05760b940d181cd058607140d581bd036606d40dd81ad03860b140e581a505c60af417582b3050209c422584170b81171e000800b0006003c1c7839107260e541cb839b075a106411d815104c6099c13682750512055c0ac829302b6057c0b182a102a605542e281f907fa100c1ff827104de0aa40b9817d030e0acc2e38213061a08142dc81e303b2073c0e381bf036e06bc16381a70b9e0ad40c4817f02ea0aac151829b04d6101c21a827304fe0af417281a5039a0b140e281ad037a06d22e7c0010016000c0078395083209d40ce82bf034a09cc1628437035a09fc0da82e5037a07340e245c78432171c113821c8b9b00040058393075a08ec0a8826d0512054c0aa85c503f21734151816b02e605f40c381910b9e0ff420183ff04e209bc15982ab02ea05fc0c485d70b72081418682130432171c113821c8b9f0004005800500220e3c1c88393072a0e5c1cd83ad0832005c11d815104c6099c136827502ae0564149815b0462055421185cf03c616ec0ec832d039e071c0df81b7035e0b1c0d3819f0ba20fc41db826f0556172c0ba827302fe0aec0c481a30326175c2e985c905860af413882a5082e16fc0d283f904d60b142b5829d035a042c14b81b5022609a40de80f7081607140e681d705d60a04220844f0ae51746000800b002a003c003801300220e3c1c88393072a116c1cb839b075a106400b823b02a2098c133826d04ea055c0ac829302b608c40a98155084617440c4817f02ea05b415582a504de16f41f183d704e615e415d80e7021a04c40d180f3022604fc16180d701f204dc2df856b0ada0e8c135829d0bb20a5c245848d04d2168c1d484c7098a15f22dfc44b085a0a0413b82eb0596075c0da81cd038a06f22e8c0010016001c0098011071e0e441c9839508b60e5c1cd83ad0832005c11d804102a2098c133826d04ea055c0ac829302b608c40aa84230326175c2e98271054a0fe41fd85bd04e60af42e481a5082213a420b82c504d60b3414e8277052e10b4134856b0816038c08580f30226031406780db01f615742c38583084e097425485ac8b9f00040058009002a)) (q (ReplayFast.packedGroup 4 0x400480150006003c0038013000a004418f832308a608ec0128039008a054414480470482054c0aa822f064e108c2e281f90b9a0e7c1d085c70b9e0bd42dc8283040a123422c830d0426086418c821d063a0884113851504aa0dcc146850109ae1364147858306f2046c294812d04c204ac2da45cf8002002c00a8003001e0e5420c827503c607640e781c7037e06dc0d782c7034e173c2dd826f0bae05d40bf818903260ad40cd827103460fe416181ab036606ec0e181cb0bb607340e281bd036a06b416281a5057a09cc25c84370b8209fc22582e305d60a022edc0010016002400a80070026116c1d68419002e08ec0a8823102aa108c0eb82e505d609fc14084c3089615ac071810b01e6044c06b80ff0b4612342ed45bb8002002c0048015001e001c0098011071e0e441c9845b072e0e6c1d68419002e08ec0a8826304ce09b40ab81590526056c0af8163054205a40b8817b030a08c40aa842307e20f8c1eb857901ce043409880f3022604fc06380cf01ae036c07d80ff026e16ec13882b10b9609cc2e882eb0502112c2b583a30ae2130c2ed848d0b451746000800b072a106413a81d70ba207340d281c5058a06f40da81ac8b9700040058009002a003c003801308b60eb420c823b02a2055421184b70982160c24685a28ba3) (ReplayFast.packedGroup 1 0x2002c00283910646007411d8021004a05441208153064e17141928329047a0d1c292806f00f2012c02985230a3e0d8411b85108b8b)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x4000000200000000480000200008000040081001020020404810141001260 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000200000000480000200008000040081001020020404810141001260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x33049d)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x200000000000000000000000000000002000000000000000000000 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000000000000000000002000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x384570025)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x80080000000000000000000000000 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80080000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x47c09b855d0ade090c2e345cd80120054002832309f208ec0128151008e09040a98327043a0c74113828f06f20e1c29445c98002002c0048015000a0e3c1c8839306460e5c1cd83ad09f2007c11d802502a2098c133826d02ae0564149815b02be058c150824102a60c9c1eb83fb047209bc154817302fa061c1598271064a0ca4292806f044e01e418d8053051e0dfc29145c38002002c0048015000e004c002838f07220e4c1ca831f08a611541cb839b075a1064240848309a6134427384cb002e08ec013803902a2098c133826d04e609d4141828502ae0564149815b02be058c150823102a6055419385c1051a16fc151816505360584135815d07a60e8c14a82910b86172c13782a902e605f40c381910576068c16181ab059606cc0dd81c305ae17140e580e30216045417180f3022604b40f080c501a603fc08f82f30aba07dc12182fd0b9208141058211062e0874110851504aa0d0413d84230b35172e008801704760544118815507e215e22e1c0010016002400a800f002600141c7839107260e54191839707360eb420c84d50996005c11d8025004e0544131826704da09cc13a815702b20a4c0ad815f02c60a840b4817102f606140c782b903420b040d481b1046209040a9832701ce045c09880f3025a04fc06280cf01a6047c09b855d0486170c16181a305760ac42e281bb059e06cc16485c90ade103c1d5858d04ca09c41968325065209dc2928421016e09e405c8335065e02b428645c98002002c0048015000e004c002838f07220e4c1ca831f0646114c22a839707360eb420c84810906139c27c84cb047600940a8826304ce09b4139827505060a140ab81590526056c0af8163054205a40b8817b030a063c15c81a1058206a40d881b9008e09040a983270b76084c106820705fe07e417a85c1051a171c14082e905d60bcc17181f703960bf416a8205041608441888317043a0c741108227051e14541bc83410a4a09ec1b2849d0515171e000800b000e004c22d8419002e08c4221844d0892164c13b832d04ca11142b245c58002002400a80070026001418f845308aa120424184e7002e08ec0a88283050a08c40a983270b76084c106820705fe07e417a85c1051a070c16b81cb05c6078417582f3050207dc22182fd0ade0814225820b04f608441a083170a2a088410e45c38002002c003801308a6115422d84190902120c00b8283050a08c42dd8213041a081c17f81f905ea06ac16581b30376070c0e582e303c20bac179828103ee110c17e856f060e1134224828704ee164c19684790aca09922dfc0010016002400a800f000e004c0028011072a0c7c2298455072e0e6c20c84810906139c26684cb002e08ec0a8827304ea0a0c142823102a6055419385bb0426083410382ff03f20bd42e0828d02d60aac0b9826f02fa0fc40c385790322039c09882bb01e604fc0d180c7026e0b0c2b881ab074606cc0dd81c305ae072c17181e105d60bcc14081f708860bf42b782050896082c13d821106820c5c28a8221043916e6000800b00120054001800700260014008838f07220e4c1ca831f0656114c22a839707360eb420c84810906139c27c84cb002e08ec01b815104c6099c136827304ea0a0c142815702b20a4c0ad8047046205542e0828d0b7209a4151829702d605cc0be818703220aec0d182c3035606cc0dd81c3039607540ef82f103ea0bec1018209041e0c542df836f095e0db41b5828f063a0c6c18b822904560844298820b06ba0814182828705fa11c40fb82f303c20ba40eb8281039a071416b81bd036a06b416281a5057a064c0c4817f02ea05b415582a504de0a741f883ff07ae09ac2bc83a3088604c409f81370ade094c225853d04f516fe000800b001200540018007002600141c78391072a0c8c2298455072e0e6c20c84810906134c26a84cd099608ec012804502a209cc13a8283050a09040a98155064e16ec109820d040e0bfc0fc82f503c6170413f85130b6e0b94171804d01760e8c0e681e105d601e406181c505e60a0403780c1037a07dc2ab81b505fa0de40d682050a4a14a4162820b07fa0d941928261034a0c4415e828b0566127c13885b107f6161c07780f3019d1706000800b001200540038013000a00441c9839508a611541d684190902120c26684cb04da09cc13a8283050a16ec109820d040e0bfc0fc82f503c612b41bb827f05ca07340e281bd036a06b416281a5057a064c0c4817f02ea16f42e085b90b7e0a8c1f182ab04dd1706000800b000e004c002838f072a0c7c1958455047600ac0a88153064e0dcc28a8069016a01e405c8055016214cc2988339048e14aa2dfc0010016002400a800300260014008838f07220e4c191839707360eb426a84cd0996005c11d802502a209b4118824102a6055419383210b72144c2db82a3009a0e8c0b582ab00f205cc137806b00de05f41f883ff07ae145c0c3857907920acc073852501e60c94067858704e116f6000800b002a000c007801300220e4c1d684d3002e08ec0a8826d0462055420583ed074216e415182ab04de0fc41f183ff07ae160c2bc80fb022604322ddc009002a139c27c8047045e086418c831d051a12c414745b98002002c001800f071e0e441cb839b04c6099c0ab81590526056c0af816505360a5c13583a504d1) (q (ReplayFast.packedGroup 4 0x6e40e081c9046209040a983270b76084c106820705fe07e417a81e30b820a342dc839f04fe0b8417281df039a0bc40e281f5037a0bec0da8203035a0824162820f034a0c5415e8193031205fc0ba85c90b7e170c20a83dd07c60f8413782a9055605cc151817d02ca0a6c0c3816104d60644159815d07460aec14a81a305220b0c13281ab05960cb40d9827703760b440e185c50396038c17180f305d6031406480cf050215742c6844304861084138857504f20c94194825706ae0cd419785250a6e01bc03c80568b7f00040058009002a00141c7839107260c8c1cb839b075a13e411d802502a2098c133826d02ae0564149815b02be058c150824102a6055419383fd08060ffc13782a902e605f40c382b304e20ca41a3852500de089c03c831b00a60a3c1bf85228b8700040058009002a001c009838f07220e4c1ca845308aa0e5c1cd83ad0832120424184e70996005c013826304ce09b4139827505060a140ab81590526056c0af8163054205a40b8817b030a063c15c81a1058208c42e0828d0b8616fc151816505360584135815d07a60e8c14a82910b9a0c5c108820b040a0bf40fb82f303c20ba417182810396110c0e181bb036606ac16482c303460aec0c8818702fa05cc154826f0b96039c08b813101e604b409f80c501a6) (ReplayFast.packedGroup 3 0x2002c0048015000e004c1ca845308aa1064240848309ce13e426684cb04e609d41418285008e16ec109820d040e0bfc0fc82f503c6170414685b90b7a05d40bf818903260af40d282c5035a06d40de81c5039a075c17281e104fe0bcc25781f7051e0bf418e8205062e084410545b98002002c00480150006003c0038013000a00441c7839107260e54191845308aa0e5c1cd83ad0832120424184d509ce1334265801704760094013803b02a2098c133826d04e609d4141828502ae0564149815b02be058c150816902e205ec0c2818f0572068416081a90362)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x8000000001000000480000200008000040081000020020404810141001260 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000001000000480000200008000040081000020020404810141001260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x384570025)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x80080000000000000000000000000 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80080000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x153c1b481e304ba07640e781c7037e06dc0d782c7034e067c2e08197031a060c0bc85cb07fe09bc15582af02ea0a9c0bf85c30311172e2df85ca8b9300040058009000600141c78391064608ec010802502a209040a9815507ca0f9c194823d0b9214941b7806f0a2601e402645bf8002002c00480150006001c009800500220e3c1c88393072a0cac191845708b60eb420c80170476008c012802f008201140a8826d04ea08c4120815302aa0f941f383210a360144040809700f2024c055806500d601bc0388077011e028428485270a4a144c13083cf06f208fc1e483c706de12b41b585170b7614b4230835d03ee092c1a783370666156c0f685bf0a9e0da40f1825d03b2073c0e381bf036e06bc16381a7033e065c0c6818302f216f41fc83fb0b16033c08780f30226039c08085cd04e60afc0ca818b030205dc0b782a70b9e09bc15585c302ea06240bf45cf8022005c11d8151046205541f885788b9b00040058009002a000c0078007002600441c9845b075a106400b823b02a209b411881550982101c2d1826b08b20a742bc82a504de05b41578175054e05fc2e181888b7b00040058009002a000c0078007002600441c9839508a611541d68419002e08ec0a8826d04ea08c40aa827105660adc0cd818b034606041618177035606cc0dd81c3039607540ef81e903e616f42e682730982101c2dc828504d6080c181829d05f60a1c15281f5055a0bc4137828307e20f5c23d85790b52045c09681288b9b0004005801107260e541d68419002e08ec0a8826d04ea08c40aa85c7057a06240d2817f058a05d40d6816d055606d4152826f037a0b4c14e83f107ae071413c826b0af20b7c1d180e704fa03cc21480c50ab9172e000800b00120054001800f000e004c0028011071e0e441c9839506560c8c22b83970736106400b823b004a00dc01c815104c6099c13a815702b20a4c0ad82310482054c0aa83e507ce058414b815d04d20a5420583ed080a0a441398265076a0e9c2b08109023e044c09680f7022a15cc2b6856704aa094c1fc84250b92146c13880510102025c1598079012602ac15e806500de01c404680a1034a14242928513058a0de41b884ad06da0dac0d685bb0a5a06d40fb8333037a07b42a281c503c609f40ec82de8b93000400580090006001c0028011071e0e441958323047600940a8824102a605541f283e706520d1c292806f011601e4049804d009e014c04185130a420dac1b18531076614622e3c0010016002400a8003000e004c1c7839107260e5422b841904ea146c1388097056a02ac15f80a1034e144c16384ad035e16ec0db81f7037e07b40e381e303b2073a2e2c0010016000c007838f07220e5c1cd826304ce055c0ac829302b6057c0b2829b052e09ac1d282688b8700040058009002a000c007800700260e3c1c88393072a11541cb839b075a106400b823b02a2098c133826d04ea055c0ac829302b608c40aa81930336068c16181ab036606ec0e181cb03aa170c13984c1080a101c2dc85c5050a09a4135820302ba0bec14b829d052a07d4152829103d60ab413281e105d205dc0eb828103020b7421f818b04fa159415b842501c209c40798403019e162a2e1c23b02a2055415f82b504e2100c1fd85c28b8b000c0078405080e09a4135829f0531170e000800b072a106400b827504620afc15e82b5034a09c416283f90b1606b409d81b5027e06f4169812f038a09e42ae82df085209f22e0c001001600441c7839107260e541cb839b075a106400b823b02a2098c133826d04ea055c118815507be11c41f183e1050e09bc1328291052a05740b0816505460aac0ba817f0312064c0cd81a3058606ac0d981bb0386072c0ea81df03d207cc2de83030b7209cc15f82bd056a069413882c508060fe42c581ad027606d409f81bd05a604bc0e282790aba0b7c214827c8b7b001c009845308aa07ec17c81f5050a0bc422f82828b7f00040058009002a001c0098011071e0e441c9839508a60e5c1cd83ad0832098c133826d04ea055c26984cb090209cc14182f303c2075c0e681c5037a06d40d682c5034a0af40c9818902fe05d40b682a502ce16fc1f183e104de0994155829105460a540b2816102b916fe000800b000a00441c7839107260e5c1cd83ad002e08ec0a8826304ce09b40ab81590526056c11881550b7e09a414b82990b7a059414e815d076e0a8c135829505560a44137826507fe0f5c1d585790aca045c096811e8b7f00040058003001e00441c7839107260e5c1cd83ad002e08ec0a8826304ce09b40ab81590526056c0af823102aa102c1f683a504d60a6c15182ab04de0fc41ff83d70af2160c086811301f516f6000800b00220e3c1c88393072e0e6c1d6801704760544131826704da055c0ac829302b608c40aa8297053205940ae82a3052a0aac148826f04ca0fc41ff83d70ac615e408f812d022d16ee0048015000e004c22a8457008e07f410185bb0512139c27c8483051a0a3c142831d05fa0c5c1028211041516ee0048015000e004c22a8047061608442dd828d0a0213941478285063a0bf410c820504260c322ddc009002a001c0098455008e08bc18c831704260c74186828f040a13dc17e82848b73002400a80070026115c02384e109e6132c146828f05120c7418583170421) (ReplayFast.packedGroup 6 0x8ec012815104c6099c136827502ae0564149815b02be09040a9815507ca0f9c2e2839f0742172c28d83290a4a022c1138093043a01f410c851504260dcc27084cb098210dc203828d05120a1413f826b062e0c3414d8211040a0a8c17e82ab03ee05d42de817f03c2062417181930396066c0e181a303760b0c0d981aa8b8b00040058009002a000c007800500220e3c1c88393072a0cac191839707360eb420c801b003a08ec012803f02a2098c133826d04ea055c0ac829302b609040a9815507ca0f9c2e082350b8a0a8c0b5817302fa061c0c8819903420b040d481b1037207040e481d303ba079c0f885c306520d1c2e48525046e01bc04580b7044e01e404980b9043a01340278083015a144c286836f095a12bc1b58359066a16ec29881f70766146412d85cd042216f40f081d7039a07140de81b5035a0b140d2819d032a062c0c081770b9e0ffc13782ab055a05d4152817f0312064c15e8273080a101c134826b053a0a5a2e7c0010016002400a8003001e001c0098011071e0e441c9845308aa0e5c1cd83ad002e08ec0a8826304ce09b40ab81590526056c11881550b9e09cc25c84c1080a101c25985bf050a09a4135820105ee0a5c17c8301053a07cc14382a505de11c4156828304de11641eb85790afe039c07980ca8b9f00040058011072a106413a85c1065a0aec15e81a303260b0c0c481ab059605fc0d9827702ea0b44155827904de10841f185d08b7b001c009845308aa115c0f582f303ea0a0c22f8481050a0a2417d830b040517360048015042e0c5c18d828d0a020a3a2dfc009002a001c009845709c213cc265828d051e0a2418d8309062a083a2e1c0010016002400a8003001e001c009800500220e3c1c88393072a0c8c22b83970736106400b801b0476008c012802f008a0544131826704ea055c0ac829302b608c4120815302aa0f941f383210b8208d428d80510102025c03c80930156019c035806f00ee022404680a10a1a149c292851304960d6419a826106f208fc1e4843106e212b41b685bb0ab6145c0fb846103da078c0ec81cf038e06fc0db81af058e069c0cf85c30b7e17341fc83fb0b0a033c087813b01e6044c09f80df01c6039c0748101025e15742de82c5034a173c13782ab02ea05fc0c481930b8e0af413482730b720a5a2e7c01107c6173a2dec5c1065a06b416681b504ee0b4c21082788b7300040058009002a000c0078007002600441c9839508aa116c1cb83ad0832006c11d8151001a09b413a81550b8208d425b84cb0982101420384b30b720a142d1855f04d6080c22c829d05f615f415281f507c607ac13781e1055a075c0bb81cd030207140c581bd032a06d40ce81ad058a06922e6c001001600540078011071e0e441cb839b002e006c11d8027006a0544006826304ce055c0ac829302b608c40aa85c1046a09c415982b7031606040bb85cd04de0fc41f183d70af2039c086813101e6044c09f80c701ea03e409b85c704d2157c14b85bd04a20da42a382430ba20e8c2b884b7096615f22e3c0010016000c00783950832005c11d815104ea08c40aa85c1065a0fb42028273057a069416281ad059a06d413b81bd038a07340eb82eb05021104224856c8b9b00040058003001e0e3c1c883970736098c133815702b20a4c0ad82ab0b9a05d414b817f04d2062420285c704e51746008801704760544118815507e20f5c2bc855d01ce03cc06245cd8002002c001800f07260eb413682ab055a05d4152817f053a062413585c7080e09ca2dfc00100160e4400e82370a1d170e000800b0006003c1c7839107260e5c1cd83ad04760544131826704da055c0ac829302b6055420183ff04e209bc15b82ab031605d40c0817f02ee062415685c7054a09cc202840704d209ac14e82968b830004005800700260e441c98457003a170411b85c30b7e143c28d8089012602022dfc001001600240018005071e0e441958323002e08ec012803502a208c4120815302aa0f941f3832906be1494037808b014a01e404980ab0096013402d8083012a1444289850904a20d2c1b7837106da0dac2a5833d0a59170e000800b0012000c007800700260014008838f07220e4c1ca831f06560c8c22a845708b6005c11d8025005600b40a882310482054c0aa83e507ce0e7c1d085cb0a360ca41a3835f0a4a01bc04580a500f2024c055804b009e015402b805d00c201f404180950a221454284834b06e6155c1be85190a9e0ecc1a7852f048e14ac1bd82490a6d1706000800b0012000c0078007002600141c88393063e0c8c22a84570476008401281510482054c0aa83e507ce17041cf83a10b96146c194823d068e1494037808b00f2024c029806100fa148428a837f06e6155a2e5c0010012001c0098005063e0c8c22a8457047600940a8824102a605541f283e700a2025c03c80ab00d201bc05385150a4a0dcc1bc85568b8300040058009002a000c0038013000a0e3c1c88393072a0cac191845708b60eb420c80170476008c012802f008201140a8826d04ea08c4120815302aa0f941f383210b8a0a8c0b5817302fa061c2e4851b00a2020404b8079012602ac032806b00de01c403b808f0142142429385250a2609841e78379047e0f241e3836f095a0dac28b85bb0a5a0d740fb824b069e0cdc199855b03da)) (q (ReplayFast.packedGroup 4 0x172c28d8329047a0d1c292806f011602dc03c80930172014c030807d015a1454286825506e60d0412583350aae0dfc29082370b92170c0e681c5037a06d40d682c5034a0aa42de817304e605f415e8187032606440c482bb02fe068c0ba82c3055606ac16582a3036609dc14d81bb05a209ac0e182d704f210d40e5827b04fe10b421182e305d60a0422884430ad2167c08a812d024d170e00480150006003c003801308aa17141cf85c903c6075c17281e104fe07ac26185c303ea0a1410182fa8b9300040058003001e001c009800507220e4c191845308aa115c11d802502a209040a9815507ca0f9c2e2839f0742172c28d83290a4a089c10e8219042617240fc81ed05ea07dc141845f09020a1414482fd061a08122e4c0010016000c0078007002600141c883930646115422b823b004a0544120815302aa0f941f385c5073e0e842e5851b06521494113821d0432084c106820703fe0bfc1028285061a120c14445c38002002c00480150006003c0038013000a0e441c9831f0646115c11d802502a209040a9815507ca0f9c2e2839f0742172c28d83290a4a022c1138093043a01f428a837309c613341468289062e084418545bd8002002c00480150006003c0038013000a0e3c1c88393072a0c7c191845508ae0e5c1cd83ad0832) (q (ReplayFast.packedGroup 3 0xc7c191845308aa115c22d801b003a08ec0108025004e00f402181510482054c0aa83e507ce0fa42e08235065a17141cf83a10b96146c194823d068e1494037808b014a02dc03c8093015602e4025805300ba0184031807d013a027c05685150a1a0dcc1ac855709e20df41bf8521046e14442e4826f07c60ffc2e882430a9e09642a8838904be15641a285548b93000400580090006003c0038013000a0e3c1c88393072a0c7c191845508ae0e5c1cd83ad0832005c00d801d04760084012802f00720544131826704da09d40ab81590526056c0af8163054208c4120815302aa0f941f385c1046a0cb42e2839f0742) (ReplayFast.packedGroup 0 0x40058009002a000c00780070026001400883910726))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x1000000480000200408000000081000020020408810141005260 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000480000200408000000081000020020408810141005260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0x115422b845b003a08ec0108025007201140a8824102a605541f283e706421494037808b044e01e4049821d00960134028805300ba0184031807d00fe086428d8517042608f423083770b760cc42dc85570a2613c41bf83a10a2a148412a82370a2216f42df854f06861564130830d06160814108831105fa0c5c14581f7051a12640f684d709ba0bac2da8281020e127c08981110b5d171e000800b0006003c1c7839107260e541cb839b075a1064131826704da09d40ab81590526056c0af85bb066216e40eb82e3039a09fc0e28435037a09ac0da829b035a0a8c16282ab034a05d415e817f032606222e2c0070026114c22a81eb05e607d414182fb08be0a122e1c0010016002400a8003001e001c0098005071e0e441c9839507860efc1e2845508ae0e5c1cd83ad083208ec012815104c6099c136827502ae0564149815b02be09040a9815507ca0f9c19085250116089c049821d00fe086428b821306ee16ec19885b909c2132c2608437080e0a34144828504fe09ac18b830d0536084410282a306160bf4155820303ee05d417d81ed02fe07d40f1818903d60b940c981e1039a170c0e281a5037a0b140da81ac8b8308ec0a8815507fe17022e1c0010016000c0078395083209d42dd83310b72066c15e81a304e60b0c21b81ab04fe06cc17181bb0396070a2e0c001001600240038013000a00441c8839307860efc1de83c50796115422b845b002e007411d8021004a009c0a882310482054c0aa83e507ce0c84292806f011601e4049805100a60174030807f0a36145c11e83770b760cc42dc855706fe148411b85bf0a9e090c1f883d70af6157407380f3018916fe0038013000a0f0c1df83c508a608ec012803d02a209040a9815507ca0f9c19085250116029404980ab00fe027428b835d0b760cb42de82590aa116f6000800b001200540038013000a0e441c983c3077e0ef41e283cb08aa115c00e823b0042009402181510482054c0aa83e507ce0fa4190852500de022c0528079012602ac025805100a60184031807f013e146c28b823d06ee16ec19885b90aae13c41bf8521046e14441c4825f0aaa0d142ac45bb8002002c0048003001e001c0098005071e0e441c9831f07860efc1de83c50796115422b8017003a08ec0108025005a0544118824102a605541f283e706421494037808b014a01e404980ab0092012c026805100a6015c030807d00fe025428d8517047a0ddc284850b0692092419b85b90aae144c1bf83a10a2a14841a982370a220dec29c45b980020024001832b07860f1411d802502a209040a9815507ca0f9c292808b0126020c1b7836b0a59) (ReplayFast.packedGroup 4 0x2c1c7839107260e541cb839b075a1064131826704da09d40ab81590526056c0af81630542172413782a90b8605cc139817d030e064415d81a3058606ac0d981bb0386072c2e381e103fa07dc2e245c98002002c004800700260014008839107260f0c1df83bd078a0f2c22a845708b6005c00e823b004200940138151046209040a9815507ca0f9c190852500de022c03c809300a2014c02e806100fe146c28b823d06ee16ec19885b90aae0dfc29082370b7e153c12183f107c60ffc1eb855d0af2031407980e68b8300040058009002a001c0098005071e0e441c9839507860efc1e2845308aa115c1cb839b075a106411d802502a2098c133826d04ea055c0ac829302b6057c0b182a10482054c0aa83e507ce0c84292808b044e024c10e807f0a2e0ddc2e0826f055205cc0be81870322170c13982bb03460b0c0d581b30376070c0e585c703c207ac0fa85c9050a1394241845f051a0a24141831705e608440fb830b040607f22e4c009002a001c009800507860efc1e2845308ae08ec01281510482054c0aa83e507ce0c84292808b044e024c10e807f0a2e0ddc17d82030b920a242738481051a0a0c18b82f3042207dc105820505f91726000800b00120054001800f000e004c0028011071e0e441c9831f07860efc1de83c50796)) (q (ReplayFast.packedGroup 3 0xf9c190852500de022c113807901260874025804d00a2014c02e806100c601f403f82190a36145c109823d08c20d741bb85bb066216e42ab851309e20dfc1d085150a42095411b85110b7a16fc2a783430ab209842e085c50b920844188831705160a3427384e509ae137414485b5061a03c418280f3050e035c25385a28b930004005800700260e3c1c88393072a114c22a8457072e0e6c1d6841904c6099c136827502ae0564149815b02be058c15085c904de0aa42e1817304e605f40c381910576068c16181ab036606ec0e181cb0b8e07842e2820304160c2c10282890902120c141828505e60bf40fb45c58002) (q (ReplayFast.packedGroup 1 0x54001800f000e004c0028011071e0e441c9831f07860efc1de83c50796115422b845b075a106400e823b0042009401c804502a209040a9815507ca) (ReplayFast.packedGroup 0 0x800b0012))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x1000000480000200408000000081000020020408810141009260 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000480000200408000000081000020020408810141009260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (ReplayFast.packedGroup 6 0x2002c00480150006003c0038013000a0e3c1c88393072a0c8c22b839707360eb420c83d3047600940a8826304ce09ac136827502ae0564149815b02be0a6c151816b02e605f40c381910482054c0aa83e507ce170427384e1051209cc15d81a3058606ac0d981bb0386072c2de8379095e171429283a1044e16fc10e82050432084c18645bd8002002c00480150006001c009800500220e441c9839506560c8c22a84570832107c11d8025005e01140a88275008e09040a9815507ca0f9c19085c109be140427384e505120a142de81f505f6080c1858211042e0a3c18e831b0432088c11382290426149c292830d04c20f2419485c3040a145c28d836f06d60bf4230835d00a214b40fb8079049607b403285b903c617240d281d904f20b140e781ad038e0b4c0da45bd8002002c00480150006003c003801300220e3c1c88393072a114c1cb839b075a10641cc83af07a60f7411d815104c6099c135826d04ea055c0ac829302b6057c14d82a302d605cc0be8187032205542e084e309c2135c13982bb03460b0c0d581b30376070c0e581d503be07ac17881e10506075c171845909b6073413f81c5073e06f40da81ad058a069415e8193031205fc0ba816d05560a94137829d07fe0a5c2bc8269021a0fb408980fb0b051706000800b00120054001800700260014008838f07220e4c1ca832b0646115422b8419083e08ec012802f008a054413a80470482054c0aa822f07ca0f9c19085c10b7a17142dd83290a36014404b807901560194035806f00e2028428b85270a2611841ae837704c20dbc1b5828d0a5a0c6412582130b9209e42e58289061a08142e681a3058606ac0d982d1038a07340eb81e103d607d42e382030b720c2c0d28211058a0c5c0d6831d036a0a3c16984f7038e0a140e782fd03b207dc0f681e28b9b00040058003001e0e3c1c88393072e0e6c1d683d304c6099c135826d02ae0564149815b02be0a6c151816b02e605f40c3819103360aec0c98273031210140bf826902ea0a5c0b682a5053916e6000800b071e0e441c9839707360eb41ce83af07a60f74208846d04760544131826704d609b40ab81590526056c0af829b054605ac0b9817d030e055410183050b720a1c13985ab057a03b415980f304e2033c20185848b9700040058009002a001c009838f07220e4c1ca845308aa0e5c1cd83ad08320f4c131826704d609b413a815702b20a4c0ad815f05360a8c0b5817302fa061c0c8804709f2132c2408483051e09cc1418285063a0aec18b81a304220b0c10581ab040a06cc17e82d103ee071417981cd03c2075a2e4c00b07320cdc19a85088b7700040058009002a000c0038013000a0e3c1c88393072a0c8c229845508ae0e5c1cd83ad08320f4c20f823b004a0544131826704d609b413a815702b20a4c0ad815f05360a8c0b5817302fa061c0c8819903420b040d481b10482054c0aa83e507ce1494037822700f20874026804f00a2144c28d84ad068e0a3428c831706ae084413c82cf0386072c0ea81df03d207cc2dd828909f21204241828f05060a1418d82f1062a07d410782fb0412080a2ddc009002a001c009845308aa0c2c10185bb050a13dc22f828f05060c6c178831503ea083c0fd8309040116ee000800b001200541c7839107260e541cb839b075a10641e9826304ce09ac136827502ae0564149815b02be0a6c151816b02e605f40c3819105f20bec10081f5061207ac10781e1062a075c18d81cd051e071427982d104e606cc15d81ab0586068a2e2c0010016002400a8003000a0e3c1c88323047600940a8824102a605541f283e706f212bc292851300de01e402645c18002002c00480150006003c0038013000a0e3c1c88393072a0c7c191845508ae0e5c1cd83ad08320e741e9841f04760084012815104c6099c135826d04ea055c0ac829302b6057c14d82a302d605cc0be8187032206640d082c1035206c4023824102a6055411783e507ce17041cf83a10a2a0dcc14683190426083410385c30a4a01bc1138079043a012c028805300ae018418b851b0aae084411e834706fa0dfc29085110b8a09e416781c3039616ec0e681c505a206cc0d582c303460aec13984cb098210dc144828504fe0c2c171820303c20bec0fa81ea8b77002400a80070026115c0eb81e103d607d42e3820306160a2426685bb04fe078c17245c7800e004c229845503fa0bec0fb828505e6117c14145c5883e0d341bd8535067214da2e1c00100160024003801307220e4c22a845706f20ca42ab851b014e02ac04b45c18002002c0038013000a0e441c9832308ae08ec01281510482054c0aa83e507ce01a403e807901260144045851b065214922dfc0010016002400a800f000e004c008845308aa0e5c1cd83d107a60f741ec823b02a200340aa84e509c6138426b828504fe15c417e82e3018e07dc0f080f305e6037c07482830abe136422c857c8b7b0004005800900060014008838f07220cac191823b004a0544120815302aa0f941f383b307921494037808b00f2024c02680830a260dbc1b585308b77001c009845308aa12042418283050a0bd417f81f88b73002400a80070026115c02384e109e6132c146828f05120c7418583170421)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x1000000480000200808000000080000020020408810141005260 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000480000200808000000080000020020408810141005260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x190465)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x800000000000000000000000000000008000 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800000000000000000000000000000008000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x6fc0db81af058e069c15f8195031606040bb816f054e16fc1e883d304d60a6c14f82a3055a171c152832d0b8609940ae8295052116f60058017047600940a882310482054c0aa83f5080216fc1e883d3073a16f407980e301ca159c2b584470aed16f6000800b0012005400780070026116c1cb839b075a106425a84cf0b7e0f4c06380d70ae2130c2d145bf8002002c00a8003001e004c1cd83ad096a133c2e285bf074610d41d285bd01e603342e084170b0116f6000800b002a000c007838f07220e4c1ca839707360eb420c84b5002e08ec0a8826304ce09b413982750506055c0ac829302b6057c0b182a10462054c0aa83f5080216ec0fc82f50b8a038c07385670b72110c137828105520bac0b981d702fa07340c381c5032206f415d81b5034606b416182c5035606940d982bd0376064c0e18189039605fc171817504fe0aac1cf82a304d2059414b45bf8002002c00480150006003c003801300220e3c1c88393072a116c1cb839b075a106425a84cf002e08ec0a8826304ce09b413982750506055c0ac829302b6057c118815302aa0fd420085bb03f20bd40f181d9039e071c0df81b7035e0b1c0d382bf032a062c0c0817702de0a9c2e2826b05360a7c15185bf04de0ab415585c7054a05d4196829d0b8605fc14b815d03120a540c98291057a09940d282c5035a06d40de81c5039a075c17282eb050210fc2de80f301c2038c2b08567076a0fe41348581073e04e413f813f098604d42d145bd8002002c00480150006003c0038013072a116c1cd83ad083212d4267802104e609d414185bb03f20bd40f181d9039e071c0df81b7035e0b1c0d382bf032a062c0c081770b8a033406b85810b4608f426185bd073e09fa2dfc0010016002400a800f000e004c008845b072e0e6c1d68419096a133c00b823b02a208c40a9815507ee0fd4200840d0b8a16e42df80e7021a04c420980f3022604fc06380cd01ae03e409b85810b460fe426384c30ace15f41d485708b8f00040058009002a000c007800700260e3c1c88393072a115c22d839707360eb420c84b5099e005c11d815104c6099c136827304ea0a0c144815702b20a4c0ad823102a605541fa84010b7607e417a81e303b2073c0e381bf036e06bc16381a7057e06540c5818102ee0ab415582a502ea0a740bf82970312064c15e81a5058a06b416681b504ee06f40e281cd03ae0b940f082eb05e60a040fb844903fa080c18582110b8e09a41cf827f0986168c06b813501e604fc07181390ad60fe42c045c58002002c00480150006003c003801300220e3c1c88393072a115c22d839707360eb420c84b5099e005c11d815104c6099c136827304ea0a0c144815702b20a4c0ad815f02c60a84118815302aa0fd420085bb03f20bd40f181d9039e071c0df81b7035e0b1c0d382bf032a062c0c0817707be10541ee83e307c209bc15482ad02e60a940be8167030e064415d81a3058606ac0d981bb0386072c2e1815d052a0a44132832d0b8a09ac14d829d05460a5c155817502fe06240c982bd034a0b140d682cd036a09dc0de81c5039a075c17281e105d60bcc14081f7089207f4101830b0422171c134839f04fe130c2d180d7026a03cc09f80e3027215ac1fc85808b8f00040058009002a000c00780070026116c1d68419099e005c11d8151008e08c40a9815507ea1004219844104fe15b425684af01c603cc06b85a309ca13dc146828f063a0c5a2e2c0010016002400a8003001e001c009838f07220e4c1ca845708b60e5c1cd83ad083212d4267801704760544131826704da09cc13a82830512055c0ac829302b6011c118815302aa0fd420085bb03f20bd41d18435074a171413f84ad095e0e7c134829702ca0a8c155817502fe06240c982bd034a0b140d681b5037a07140e681d703c20bac179828103ee110c0fe85670406038c18580f30422032406b85750b4613ac272828f051a0c7418b45c5800a0c8c00b823b004e00ec0a882830462054c0aa83f5080216ec0fc82f503c60b8c17282eb039a0a040e28443037a0b442b381b501c60b2c0798277018a03242ae85750842090c12b827906ae0cd4197850d0a6e019c03c80568b87000400580150006003c1c98395075a106425a826d04e609d414185bb03f20bd40f181610532059414e82a304d60aac21a83a502ea09a40bf839f031209fc0c982e5057a07340d281c5058a06f40da81ac8b77002400a80070026115422b84cf0512011c117821b042a0c3c10381ff05fe16ec102828509620c34272828d0632084a2dec00100160e3c1c88393072e0e6c1d6826304ce09b40ab81590526056c0af829b0b7a0a8a2e0c0010016005400780070026116c1cd83ad083212d426780cb019a035c2c085a307f61324262857e8b7f00040058015000e004c22d83ad0832133c1eb85b901ce03cc06580d70b461324262857e8b7b00040058011071e0e441c9839707360eb400b823b02a2098c133826d02ae0564149815b0462054c0aa83f508020aac1568175054a05fc14e818902c20a5c15a815d04d209c414a83f9052209941da83a70ac2159c08f812d022916ee0048015000e004c22a8457099e0a24023822f04360854187820703fe0bfc1028285061a13dc109828f063a08622dcc01704760544118815302aa0fdc20083d70af1) (q (ReplayFast.packedGroup 2 0x5c11d81510462054c0aa83f707ea100420685c50b7e0f641ce85bd0b7609bc2dc80e7021a04c40798113027e035c07c81370b46159c26383a90af916ee000800b002a003c1c7839107260e541cb839b075a106425a826304ce09b413982750506055c0ac829302b6057c2dd81f905ea078c0ec81cf038e) (ReplayFast.packedGroup 0 0x800b002a003c00380130022116c1d68419099e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x1000000000000880000200008000000091000020020404810141001260 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000880000200008000000091000020020404810141001260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x384530025)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0xa0000000000000000000000000 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x5c11d802102a2098c133826d04e609d4142828902ae0564149815b008e08c40a98155045e0fdc20085cf039e071c0df81b7035e0b1c0d382bf032a062c0c08177097a138c27a8431086612ec2df85d1050217541348297053a0a94156826f07c60f5c2bc80e701e603342c0823d0b7207b40fb82fd040a0c34109821906320c7414684b1051d1746000800b002a003c003801307360eb425a8481002e08ec01381510462054c0aa83f5080210fc223856b01c604dc079813f018a0334098858107f615742e982430ba209ba2eac001001200540038013000a0c7c191845508ae117c2408017047600940a882850512011c118824102a60554117832707ea100424482e903d607d417d82030616084410b85d5051e0de4258828d062e0c6410e821306220884113830d0a2a1494102834106ca0bf414581f703da0bac0eb81cd05ae09ec24e856b0b36042c08980fe8b7f00040058009002a003c0038013000a00441c7839107260e5418f832308aa115c1cb839b075a106425a845f0902005c00d823b00420094013804502a2098c133826d04e609d4142828902ae0564149815b008e08c4120815302aa08bc19383f5080212242e781cf038e06fc0db81af058e069c15f8195031606040bb856701c604dc0a080f3027e053c06280cd026205342c0823d07f6157412185d304de0aac15685d102ea0a941f0823502fe0a740c48297032609a415e81a5058a06b40da81bd038a0b640e681d703c207ac0fa82fb04060c2c10882170baa0a3c1bc837d096216fc1468493062e0c6410e83110442089c28a85250a520d041b2826104f60a2c24e85b08bab0004002831f047605440238153064e0c7418d831704420a341b985148ba7004400b823b02a208c40a9815507ee10041f185788ba300040058009002a003c0038013000a0e3c1c88393072a0c7c191845508ae0e5c1cd83ad083212d411d815104c6099c136827304ea055c0ac829302b6054c19385cf039e071c0df81b7035e0b1c0d382bf032a062c0c0817705560ab40ba82a502fe0a740c48161052e064c0ae8269057a0a540d28291058a09940d682cd065a06d413b81bd05a6108421381c504f20b7c1ab8335065e09f42868067010e01e4049805700c201f429b851506f60dcc2ab45cf80120054003801308aa115c22f8481050a0a24023822f04360854187820705fe07e40f781e503b20b9c0f181ed03ee0bf4102830d0426086418c831d0b9e09fc27184f5051a12c414745cf8012005425684af0b8d1736000800b002a000c007800700260e4c1ca845b07360eb420c84b508be120400b823b004e0104021815104da09cc13a823102a605541fa840109120e8c21a83a504d20a640b382a502da05d40bf818903260af40d282c5035a06d40de81c5039a075c2e582810886159c071814101e6053c06280c9019a033c06980db01ba05342c083fb082e15742ba85890486125c275845104ba16cc2d685930a0a097c24f84a50b5d172e0048015000e004c22a845708be12041428289008e08bc10d8215061e081c17f81f903de0bb417582e503da09fc0fb84ad095e0bf42e3820504260c322e4c005064608ec010802502a209040a98327064a0ca411e851f0a4a014c03c806e8b8f002400a8047045e086418c831d051a140414745c58002002c00a800f000e004c008839707360eb425a8481002e08c413585c507f21604066811901e604b407081210ae20ed41d385608b8b00040058015001e001c009838f07220e4c1ca845508ae0e5c1cd83ad083212d422f8481002e08ec0a8826304ce09b41398275050a0a240ab81590526056c023823102a6055411783f707ea100410d8215061e081c17f81f903de16f41348571052e031c090829d01e604b415280e301ce04642b38581087e0fec140857905da09bc0ec82ad039e05dc0e38181037e062c0db8195035e0afc16381a68b7700040058015001e001c009800500220e6c1d684b50902005c11d803f02a208c40a9815507ea10041d183ab0ace038c08a80f3025a032c066811f0b0215942b083fb082e16ec1dd825b0afd170e001800f02c20a6414e8269074a09aa2e0c009002a0014191823b004a0544023824102a608bc193832104320c6410e831d0446089c14785170a4e14041c1828c8b7f00040058009002a003c0038013000a0044195845b072e0e6c1d68419096a117c24080170476009c0198151001a08c40a9815507ee0fd420084890ace038c085811501e6044c09680c5018e032c06680cf01a6036407e80ff0206047c2c085650ac20fec2dd83bb08c616242ae85710afe090c23784bd09ea12ec2d3847308fe164c2d284950b22093c2cd45bd8022005c11d81510462054c0aa83f508020ed41d385610ace047c09681148b77000400580150006003c0038013000a004422d839b075a12d422f8481002e08ec01d81510462054c0aa83f5080210d41d5856701c60454079812d018a032406580cd019e035406c811f0aea16042b0825707f60eec2c4855d0afe13f421d84970b4e11d42ce45b98002002c00a800f00220e5420c84b5002e08ec0a8827304ea08c40a9815507ee0fd4200816d055a05d4137817f07c60f5c2bc81890262064c15a813f057a09c409b81a507f215ac2b382c5088e06b414081b505d606f40eb81cd0389) (ReplayFast.packedGroup 6 0x10042df83a3086a0e942e6839f04fe174c1d58443081e0a042e581cd038a06f40da81ad058a069415e8193031205fc0ba85c501e6038c07385c90ad60a8c0b2816102ba0a541488265065a171c13782a902e605f40c381910576068c16181ab059606cc13b81bb085a070c16b81cb04f60b8c1a082eb0a2a07b411081f7043a0bf410c820504260c322e3c011002e08ec0a8823102a605541fb840107c60f5c2bc45c58002002c0048015001e001c009800500220e3c1c88393072a115422b839707360eb420c84b508be120400b823b004201040a8826304ce09b41398275050a0a240ab81590526056c0af8163054205a40b8817b030a063c15c81a1058208c40a9815507ee0fd420080c50196033406780db01ba160411e83fb0b12157412e85c504de0f8c2bc810d0262044c09f80fd020604dc2b584950b8e16cc27884ef09fe15fc23383b90baa1704186820505fa07dc0f682eb05c6072c0e181bb036606ac16482c304ee068c19682bb04ca06441488187052a05f40ae817302c205ac15181648b8308ec0a8804702a608bc10d8213062617041b2828a8bab08ec0a8815302aa0fdc244845d085616922e3c0010016002400a800700260044195845b0832120411d8151001a054c0aa83f70912140426c85ad0936128c24e85910b491716000800b002a003c0038013000a0e3c1c88393072a0c8c22a8457072e0e6c1d68419096a117c240826304ce09b41398275050a0a240ab81590526056c0af816305420aa41558173054605f40b2818702c206440ae82bb052a068c14882c304ca06ac165832d036609dc0dd82d10842070c13c81cb066a0cbc171850d05d6087c0f6821d03ee086417e8213061a08122e9c0010016002400a800f000e004c0028011071e0e441c98395063e115422b845b072e0e6c1d68419096a117c240801704760084013803900760104021804502a2098c133826d04e609d4142828902ae0564149815b02be058c150823102a6055419383f508021034244856701c6042c09b814101e6044c09f814f018a032406680cf01a6036c06e8107026205342c0823d07f6105c2c4855d0ba615d412e824304de095c24b84fd055216cc2d6817309be136412f817d030e064415d81a3058606ac0d981bb0386072c17185c505020bac0f681f705fa081418682130432171c10e837906fa088411685590a2a098412a85b48b8b000400580070026116c20c823b02a2054c0aa84010912127c22885050b2612942d745cd8002002c00a800f000e004c008838f07220e4c1ca839707360eb420c84b50902005c00d823b0042009c0a8826304ce09b4139827502ae0564149815b0462054c0aa83f50802173c0e781c7037e06dc134829702ca0a8c0b5817302fa061c0c882bb03460b0c0d581b30b9203cc06280cd0b0208f41fd85cd0aba05741218295052217142b38137027e04c42e9826f055605d40bf818903260af40d282c5035a0b340da82d30baa0f8411a85ba8b8b0eac22182810b9607340e281bd05a206d416585d48b9300040058015001e00441ca8419096a005c11d815104e609d4118815302aa0fdc1fa840101c6039c2b384430502172c0e681c5037a06d40d682c5034a0af40c9818902fe05d4155826f07c60f5c2bc45bf8002002c00a800f000e004c1c7839107260e541cb839b075a106425a8481003a098c133826d04e609d40ab81590526056c0af85cf039e071c0df81b7035e0b1c0d382bf032a062c0c0817702de0a9c135829b053e0a8c0b5817302fa061c0c882bb03460b0c0d581b30376070c0e581d50b7e0fe411b83b10b02033407980e70ba609bc155817502fe062415a8271068e17222dfc00100160054001800f000e004c008838f07220e4c1ca839707360eb420c84b50902005c00d823b004e0544131826704da09cc13a81570462054c0aa83f50802173c0e781c7037e06dc0d782c7034e0afc0ca818b030205dc2df85c5074217442b380e3026e03cc09f80c5019a04c42c083fb0aba174c121826f05560ab40ba82a502fe170c0c4815d03260a5415e8291034a0b140d682cd036a0b4c2ea83e1046a16f22eac001001600240018005071e0e441918265065a09dc210827906ae0cd4197850d00ce01e402680570a260dc429b45d18002002c00a800f000e004c0028011071e0e441c98395072e0e6c1d68419096a117c2408017047600840a8826304ce09b4139827502ae08c40a9815507ee0fd42008489074e110414085cb039a07140de81b5035a0b2c16281a5057a064c0c4817f02ea05b415582a504de170c1f183d70af20574073810d02620a540798113027e0a4406280cb019a033c06e8103026e09942ae85810ad60cb411e827708ba10ac2d284d908ce16cc274858909fe15fa2e5c5cb03ad1716000800b002a000c0078007002600441ca845508ae0e5c1cd83ad083212d422f8481002e006c11d802502a209cc13a82850512011c118824102a6055411783f50802086c10a830f040e0bfc0fc81ef0ae2031c09080f3025a038c07280e70232159c2b58581088e0fec14085770ba60bb41f0823504de1714155839f02ea09fc0bf82e5031207340c981c5057a06f40d281b5035a0b122dfc0010016002400a8003001e001c0098011071e0e441c9839508aa115c1cb839b075a106425a845f0902)) (q (ReplayFast.packedGroup 4 0x6bc16381a7057e06540c5818102ee05bc15385bf07a20f4c20f83dd07b20f541ce841b04d60a6c14f82a302d605cc0be818703220aec0d182c3035606cc2e6826f0af2043408b81310292044c096813f029e03e40928137028605142b3856b088e0a042bb83a108660ea42e5857d039a11f42358469038a06f416881b504f206b416582c5034a0af40c9818902fe05d40b682a50b86057414a829104ca0cb419a82770b3216522e6c0010016002400a800f000e004c002838f07220e4c1ca832308aa115c1cb839b075a106425a845f09020064131826704da09cc13a82850512055c0ac829302b6057c2e781cf038e06fc0db81af058e069c15f8195031606040bb85bf07a20f4c20f823304d60a6c15182ad05560a940ba829d02fe05840c4815d03260a5415e8291034a099416281ad036a06f416981c504f2073419a81d70a1a0784043821f03d6024c10e81f50106086417d821304060c34185820504220bf410b831703ee0c6c0f681e305ca173413f84e309ea0a34258828e8b9b0004004800306560dbc1b5852c8b7f000400580150006003c0038013000a0e3c1c88393072a0c7c22a8457072e0e6c1d68419096a117c240801704760544131826704da09cc13a82850512055c0ac829302b6057c0b182a10462054c0aa832707ea) (q (ReplayFast.packedGroup 1 0xe5c1cd83ad083212d400b823b004a0544131826704da09cc13a815702b20a4c0ad815f046209040a9815507ee0fd4200840d0b9e073c0e381bf036e) (ReplayFast.packedGroup 0 0x800b002a000c007801300220e3c1c88393072a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x2000001000000880000200008000000091000020020404810141001260 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000001000000880000200008000000091000020020404810141001260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x384530025)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0xa0000000000000000000000000 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa0000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x47605440a983f302a9)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x880000000000000000000000000000008800000000000 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x880000000000000000000000000000008800000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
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
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b16 : plus l z d 16 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j11.mp) (eq.mp a))
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
  have b87 : plus l z d 87 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 87 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
  have b6 : plus l z d 6 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 5 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j15.mp) (eq.mp a))
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j16.mpr trivial)
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j17.mp) (eq.mp a))
  by_cases h_89 : (∃ i,(z i).2.val=24 ∧ (z i).1≠(z 0).1)
  ·
    have b89 : plus l z d 89 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 89 = true ↔ (∃ i,(z i).2.val=24 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 24 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_89)
    by_cases h_25 : (∃ i,(z i).2.val=24 ∧ (z i).1=(z 0).1)
    ·
      have b25 : plus l z d 25 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 25 = true ↔ (∃ i,(z i).2.val=24 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 24 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_25)
      exact peel_all [47,51,175,179] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl <;> simp [b23,b25,b87,b89]) rfl
    ·
      have b25 : plus l z d 25 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 25 = true ↔ (∃ i,(z i).2.val=24 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 24 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_25) (eq.mp a))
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
          exact peel_all [101,103] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b50,b51]) rfl
        ·
          have b50 : plus l z d 50 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 49 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_50) (eq.mp a))
          exact peel_all [5,6,9,12,24,30,32,40,47,50,58,65,77,96,100,103,135,153,175,179,204,229] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b12,b15,b16,b20,b23,b25,b29,b32,b38,b48,b50,b51,b67,b76,b87,b89,b102,b114]) rfl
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
          exact peel_all [101,103] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b50,b51]) rfl
        ·
          have b50 : plus l z d 50 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 50 = true ↔ (∃ i,(z i).2.val=49 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 49 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_50) (eq.mp a))
          exact peel_all [5,6,9,12,24,30,32,40,47,50,58,65,77,96,100,103,135,153,175,179,228] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b12,b15,b16,b20,b23,b25,b29,b32,b38,b48,b50,b51,b67,b76,b87,b89,b114]) rfl
  ·
    have b89 : plus l z d 89 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 89 = true ↔ (∃ i,(z i).2.val=24 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 24 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_89) (eq.mp a))
    by_cases h_25 : (∃ i,(z i).2.val=24 ∧ (z i).1=(z 0).1)
    ·
      have b25 : plus l z d 25 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 25 = true ↔ (∃ i,(z i).2.val=24 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 24 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_25)
      by_cases h_71 : (∃ i,(z i).2.val=6 ∧ (z i).1≠(z 0).1)
      ·
        have b71 : plus l z d 71 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 71 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 6 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_71)
        by_cases h_7 : (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1)
        ·
          have b7 : plus l z d 7 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 6 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_7)
          exact peel_all [15,143] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b7,b71]) rfl
        ·
          have b7 : plus l z d 7 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 6 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_7) (eq.mp a))
          exact peel_all [5,6,9,12,14,24,30,32,40,47,51,58,65,77,103,135,143,153,175,178,204] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b7,b12,b15,b16,b20,b23,b25,b29,b32,b38,b51,b67,b71,b76,b87,b89,b102]) rfl
      ·
        have b71 : plus l z d 71 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 71 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 6 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_71) (eq.mp a))
        by_cases h_7 : (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1)
        ·
          have b7 : plus l z d 7 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 6 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_7)
          exact peel_all [5,6,9,12,15,24,30,32,40,47,51,58,65,77,96,103,135,142,153,175,178,204] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b7,b12,b15,b16,b20,b23,b25,b29,b32,b38,b48,b51,b67,b71,b76,b87,b89,b102]) rfl
        ·
          have b7 : plus l z d 7 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 7 = true ↔ (∃ i,(z i).2.val=6 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 6 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_7) (eq.mp a))
          exact peel_all [5,6,9,12,14,24,30,32,40,47,51,58,65,77,96,103,135,142,153,175,178,204] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b7,b12,b15,b16,b20,b23,b25,b29,b32,b38,b48,b51,b67,b71,b76,b87,b89,b102]) rfl
    ·
      have b25 : plus l z d 25 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 25 = true ↔ (∃ i,(z i).2.val=24 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 24 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_25) (eq.mp a))
      by_cases h_121 : (∃ i,(z i).2.val=56 ∧ (z i).1≠(z 0).1)
      ·
        have b121 : plus l z d 121 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 121 = true ↔ (∃ i,(z i).2.val=56 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 56 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_121)
        by_cases h_57 : (∃ i,(z i).2.val=56 ∧ (z i).1=(z 0).1)
        ·
          have b57 : plus l z d 57 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 57 = true ↔ (∃ i,(z i).2.val=56 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 56 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_57)
          exact peel_all [103,115] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b51,b57]) rfl
        ·
          have b57 : plus l z d 57 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 57 = true ↔ (∃ i,(z i).2.val=56 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 56 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_57) (eq.mp a))
          exact peel_all [5,6,9,12,24,30,32,40,47,50,58,65,77,96,103,114,135,153,175,178,204,243] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b12,b15,b16,b20,b23,b25,b29,b32,b38,b48,b51,b57,b67,b76,b87,b89,b102,b121]) rfl
      ·
        have b121 : plus l z d 121 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 121 = true ↔ (∃ i,(z i).2.val=56 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 56 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_121) (eq.mp a))
        by_cases h_57 : (∃ i,(z i).2.val=56 ∧ (z i).1=(z 0).1)
        ·
          have b57 : plus l z d 57 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 57 = true ↔ (∃ i,(z i).2.val=56 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 56 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_57)
          exact peel_all [103,115] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b51,b57]) rfl
        ·
          have b57 : plus l z d 57 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 57 = true ↔ (∃ i,(z i).2.val=56 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 56 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_57) (eq.mp a))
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
              exact peel_all [85,213] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b42,b106]) rfl
            ·
              have b42 : plus l z d 42 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 42 = true ↔ (∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 41 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_42) (eq.mp a))
              exact peel_all [5,6,9,12,24,30,32,40,47,50,58,65,77,84,96,103,114,135,153,175,178,213,242] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b12,b15,b16,b20,b23,b25,b29,b32,b38,b42,b48,b51,b57,b67,b76,b87,b89,b106,b121]) rfl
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
              exact peel_all [5,6,9,12,24,30,32,40,47,50,58,65,77,85,96,103,114,135,153,175,178,204,212,242] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b12,b15,b16,b20,b23,b25,b29,b32,b38,b42,b48,b51,b57,b67,b76,b87,b89,b102,b106,b121]) rfl
            ·
              have b42 : plus l z d 42 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 42 = true ↔ (∃ i,(z i).2.val=41 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 41 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_42) (eq.mp a))
              exact peel_all [5,6,9,12,24,30,32,40,47,50,58,65,77,84,96,103,114,135,153,175,178,212,242] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b6,b12,b15,b16,b20,b23,b25,b29,b32,b38,b42,b48,b51,b57,b67,b76,b87,b89,b106,b121]) rfl
