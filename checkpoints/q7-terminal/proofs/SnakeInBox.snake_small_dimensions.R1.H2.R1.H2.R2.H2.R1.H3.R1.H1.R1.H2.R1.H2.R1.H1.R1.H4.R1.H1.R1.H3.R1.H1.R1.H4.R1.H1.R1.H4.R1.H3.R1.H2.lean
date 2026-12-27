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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4211067))) (.fork (leaf 4522433) (.fork (leaf 46734412128261) (leaf 4489617)))) (.fork (.fork (leaf 4243765) (.fork (leaf 138003676356763) (leaf 83022725570691))) (.fork (.fork (leaf 466329117457) (leaf 16084282273381965851)) (.fork (leaf 56007327) (leaf 136902151184565))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 9 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (leaf 56628540203047) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 141304224768221) (.fork (leaf 4506053) (leaf 62129454243881))) (.fork (.fork (leaf 52615184480) (leaf 131407143526599)) (.fork (leaf 42548682827) (leaf 470490374939))))) :=
  ⟨⟨⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107211444477955) (.fork (leaf 1129071441495734758279360872520) (leaf 139104396091565))) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 54516201) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 121510599237829))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473269) (leaf 41206341687))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4292977) (.fork (leaf 57236277) (leaf 141304358904001))) (.fork (leaf 59930162339885) (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072)))) (.fork (.fork (leaf 56318661) (.fork (leaf 103915996946589) (leaf 689))) (.fork (.fork (leaf 123709890961569) (leaf 113811198713999)) (.fork (leaf 124806583574659) (leaf 475457037097))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 20 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588029) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630)))) (.fork (.fork (leaf 440421933773) (.fork (leaf 66528440279127) (leaf 138005018599635))) (.fork (.fork (leaf 106113677893777) (leaf 472101184289)) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 6 13 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99509627953189) (.fork (leaf 4538825) (leaf 120409073868827))) (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 4399639)))) (.fork (.fork (leaf 125909316427875) (.fork (leaf 114908697043081) (leaf 54860307))) (.fork (.fork (leaf 95119231787051) (leaf 123709085524113)) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 22 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105066770555) (.fork (leaf 4407763) (leaf 124807926014083))) (.fork (leaf 130307766132963) (.fork (leaf 85222285795459) (leaf 452503003883)))) (.fork (.fork (leaf 601) (.fork (leaf 109412615250051) (leaf 4506095))) (.fork (.fork (leaf 467537224469) (leaf 119310502125765)) (.fork (leaf 67627146567755) (leaf 673))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571533) (.fork (leaf 44535523155985) (leaf 4506029))) (.fork (.fork (leaf 4538837) (leaf 113812943986823)) (.fork (leaf 455724622579) (leaf 42817151055)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 4506097) (leaf 106113677910161))) (.fork (.fork (leaf 470893077275) (leaf 67626072629275)) (.fork (leaf 136903762026649) (leaf 107213323526147))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243787) (.fork (leaf 102815008776219) (leaf 141304358510783))) (.fork (leaf 4563499) (.fork (leaf 54696447) (leaf 4260137)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 58384681) (leaf 97318390046765))) (.fork (.fork (leaf 51809779796) (leaf 56630687899719)) (.fork (leaf 4588005) (leaf 55450203))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide)) (by decide +kernel)),⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42145980485) (.fork (leaf 1178595087991454503742496931932) (leaf 110511187370119))) (.fork (leaf 122606218076303) (.fork (leaf 57285435) (leaf 851768032564776548909739212824)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 119311441764505) (leaf 4456857))) (.fork (.fork (leaf 56367819) (leaf 106115691307167)) (.fork (leaf 124801751244899) (leaf 54352341))))) :=
  ⟨⟨⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 126, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)) (by decide +kernel)),⟨(monoC true 25 9 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4587983) (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942))) (.fork (leaf 476933612333) (.fork (leaf 140204578889951) (leaf 1124119076801887445821395845190)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 43756789853) (leaf 4407775))) (.fork (.fork (leaf 53926305) (leaf 139104664330421)) (.fork (leaf 123708011454609) (leaf 4538779))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 30 61 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (.fork (leaf 450892194535) (leaf 4424185)) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 4571585) (.fork (leaf 49796268086) (leaf 4506083))) (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 134702591025205) (leaf 138003407790235))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 57056031) (leaf 15940131898786537499))) (.fork (leaf 44964896879) (.fork (leaf 4440533) (leaf 4587973)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 55614063) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 31339772813353) (leaf 53565813)) (.fork (leaf 88521357598865) (leaf 57465681))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),⟨(monoC true 24 6 (by decide)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),⟨(monoC true 16 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 4325683))) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 16480603444543774819) (leaf 120407060602907)))) (.fork (.fork (leaf 56548065) (.fork (leaf 4489697) (leaf 54663675))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 123709085573265)) (.fork (leaf 4276601) (leaf 72022507954179))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 21 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 4243837) (leaf 51407077454))) (.fork (leaf 453979579121) (.fork (leaf 851768033450251791294590943256) (leaf 141304224751841)))) (.fork (.fork (leaf 62125695672361) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))) (.fork (.fork (leaf 106115691372719) (leaf 113811198697607)) (.fork (leaf 58203051) (leaf 457201197817))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 15 31 5 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(incC true 17 35 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55528894341157) (.fork (leaf 136905641205941) (leaf 106113677861009))) (.fork (.fork (leaf 57662313) (leaf 4530727)) (.fork (leaf 1134023806189555049689116655690) (leaf 140203907735727)))) (.fork (.fork (leaf 4440475) (.fork (leaf 464852542219) (leaf 48051224604))) (.fork (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392)) (.fork (leaf 137997233119323) (leaf 4243795))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),⟨(incC true 22 44 9 (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 58384725) (leaf 140204578660475))) (.fork (leaf 70926889607261) (.fork (leaf 50601672770) (leaf 99516339658901)))) (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 139103322218653) (leaf 57105189))) (.fork (.fork (leaf 141304358969569) (leaf 68727060930605)) (.fork (leaf 15940171481205268579) (leaf 56187573))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001260109979) (.fork (leaf 45636067449) (leaf 69823216672815))) (.fork (leaf 113809185431687) (.fork (leaf 443643552467) (leaf 124805644050563)))) (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 96214716899371))) (.fork (.fork (leaf 135804653084887) (leaf 127007083520135)) (.fork (leaf 53823291506) (leaf 641))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 29 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69827109511271) (.fork (leaf 4588017) (leaf 88521223381137))) (.fork (leaf 57613155) (.fork (leaf 22541129293829) (leaf 132503030833297)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 4456905) (leaf 16228415060087103611))) (.fork (.fork (leaf 464449839883) (leaf 129207986053219)) (.fork (leaf 137997098901619) (leaf 1158785629363652716749034520660))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 27 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023825015) (.fork (leaf 4391271) (leaf 52212482138))) (.fork (leaf 631) (.fork (leaf 110511187435657) (leaf 437334549187)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4407711))) (.fork (.fork (leaf 4506031) (leaf 4227417)) (.fork (leaf 141303956250817) (leaf 123709622509721))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 76425118900227) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (leaf 4538777) (.fork (leaf 105015642808479) (leaf 124801482776611)))) (.fork (.fork (leaf 4473335) (.fork (leaf 100617059360903) (leaf 58399683))) (.fork (.fork (leaf 11545476112387) (leaf 96218744217647)) (.fork (leaf 119307280507029) (leaf 136901614297269))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 655) (.fork (leaf 53959077) (leaf 473577759523))) (.fork (leaf 99517816021045) (.fork (leaf 101716972740661) (leaf 83022322917507)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 56908557) (leaf 4424129))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (leaf 58384761))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 7 4 (by decide)),(incC true 28 56 8 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),⟨(monoC true 23 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204713140347) (.fork (leaf 4243835) (leaf 4555201))) (.fork (leaf 55530505150469) (.fork (leaf 4506001) (leaf 57729259741193)))) (.fork (.fork (leaf 101716973494325) (.fork (leaf 138003407855771) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 121506572230797) (leaf 4432411)) (.fork (leaf 16079778123998781467) (leaf 665))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440461) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 100615985488007) (leaf 455456154355)))) (.fork (.fork (leaf 635) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 4538783) (leaf 57449295)) (.fork (leaf 106114751783085) (leaf 1129071441495703231432567619656))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel)),⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 4 (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826572574767) (.fork (leaf 56531679) (leaf 54532587))) (.fork (leaf 114912858284177) (.fork (leaf 72019286728707) (leaf 138004481663099)))) (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 1119166712108040132263515553860) (leaf 55401045))) (.fork (.fork (leaf 615) (leaf 822053845287203943693542785036)) (.fork (leaf 141304358772929) (leaf 68726792233005))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),⟨(monoC true 21 7 (by decide)),(monoC true 10 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885))) (.fork (leaf 124801482793059) (.fork (leaf 96217938911367) (leaf 54303183)))) (.fork (.fork (leaf 58186665) (.fork (leaf 141304358985975) (leaf 54494462076))) (.fork (.fork (leaf 457066963705) (leaf 4456887)) (.fork (leaf 645) (leaf 29140078370853))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩⟩,⟨⟨(monoC true 30 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (leaf 40134925950981) (.fork (leaf 68725718556749) (leaf 569)))) (.fork (.fork (leaf 99509627953173) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 46732801122309)) (.fork (leaf 129208120270947) (leaf 114909770817677))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54876693) (.fork (leaf 132505178546321) (leaf 137997233119347))) (.fork (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928)) (.fork (leaf 58384717) (leaf 140204578857083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 98416693764227) (leaf 55253571))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 911196408632676376074215096368)) (.fork (leaf 4522397) (leaf 57088803))))) :=
  ⟨⟨⟨(monoC true 12 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 56171187) (leaf 138001394393243))) (.fork (leaf 45501833335) (.fork (leaf 87420906365063) (leaf 443509318355)))) (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 58006419) (leaf 4440573))) (.fork (.fork (leaf 639) (leaf 4530727)) (.fork (leaf 123705863954577) (leaf 106114751766673))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 4325661) (leaf 136904835801289))) (.fork (leaf 16480616639220310139) (.fork (leaf 120407194820635) (leaf 45631544647683)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 4588001) (leaf 4276521))) (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 51944013910))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421443301511) (.fork (leaf 454248047345) (leaf 629))) (.fork (leaf 4210999) (.fork (leaf 67627683438675) (leaf 122608365592731)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 16228362279233740827) (leaf 138004616012003))) (.fork (.fork (leaf 4473241) (leaf 461765157637)) (.fork (leaf 140200686117039) (leaf 124802288115811))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 931005867666333555936184696888) (leaf 4407799))) (.fork (.fork (leaf 58383297) (leaf 105015105904687)) (.fork (leaf 140204578889919) (leaf 136905372803301)))) (.fork (.fork (leaf 55958169) (.fork (leaf 653) (leaf 111610833232003))) (.fork (.fork (leaf 53942691) (leaf 56628003282983)) (.fork (leaf 134705544077493) (leaf 99513654485013))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 18 5 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (leaf 42336097181701) (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 55056939) (.fork (leaf 137996964552795) (leaf 4456953))) (.fork (.fork (leaf 58384743) (leaf 841863303177095435342177665044)) (.fork (leaf 139105067163771) (leaf 4596271))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 13 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 50 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571537) (.fork (leaf 452368769771) (leaf 91819355463811))) (.fork (leaf 67627280851043) (.fork (leaf 15935627749403353115) (leaf 56138415)))) (.fork (.fork (leaf 136901614280857) (.fork (leaf 671) (leaf 4505997))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 140204444672231)) (.fork (leaf 473980461859) (leaf 4440493))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),⟨(incC true 14 28 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(monoC true 19 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067180253) (.fork (leaf 57731273269289) (leaf 455590388467))) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 123710025162911) (leaf 53582199)))) (.fork (.fork (leaf 4456945) (.fork (leaf 106113677910169) (leaf 470758843163))) (.fork (.fork (leaf 136903762026697) (leaf 89620063739907)) (.fork (leaf 69826438291503) (leaf 16476099295160590435))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125909315919971) (.fork (leaf 4522465) (leaf 54680061))) (.fork (leaf 4301323) (.fork (leaf 58384669) (leaf 4407803)))) (.fork (.fork (leaf 4268551) (.fork (leaf 1119161876109595754168954421316) (leaf 4506085))) (.fork (.fork (leaf 55433817) (leaf 110510650499207)) (.fork (leaf 435857973953) (leaf 122606218076311))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),⟨(endC h 13 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))) (.fork (leaf 4243739) (.fork (leaf 812149115899509319876720771140) (leaf 56351433)))) (.fork (.fork (leaf 54335955) (.fork (leaf 4506063) (leaf 476799378221))) (.fork (.fork (leaf 96218744414255) (leaf 70927023808625)) (.fork (leaf 136904835915977) (leaf 55827081))))) :=
  ⟨⟨⟨(monoC true 25 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩,⟨⟨(monoC true 9 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43488321625) (.fork (leaf 1183547452611514839356069757022) (leaf 85221614641283))) (.fork (leaf 136905641074869) (.fork (leaf 123705863905425) (leaf 472369652513)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 38655893521) (leaf 1168690358751333830316596461656))) (.fork (.fork (leaf 132507191861423) (leaf 4489627)) (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718))))) :=
  ⟨⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel)),⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54431396159491) (.fork (leaf 990414902064898750246649135120) (leaf 55024167))) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 117110136316053) (leaf 452771472107))) (.fork (.fork (leaf 4424117) (leaf 4473223)) (.fork (leaf 53002939) (leaf 467805692693))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 1 (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358969537) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 138001260044443)))) (.fork (.fork (leaf 681) (.fork (leaf 475322802985) (leaf 66528440164439))) (.fork (.fork (leaf 4522493) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 29 59 10 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66524279119913) (.fork (leaf 53746059) (leaf 138005152948451))) (.fork (leaf 106113677893785) (.fork (leaf 4555265) (leaf 99513654485043)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 4473289) (leaf 16223910910703919227))) (.fork (.fork (leaf 56711925) (leaf 47245819920)) (.fork (leaf 133606032564323) (leaf 4374825))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)),⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901611) (.fork (leaf 70927023825007) (leaf 4440517))) (.fork (leaf 66528037642343) (.fork (leaf 100615582834823) (leaf 42414448713)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 141303956119745) (leaf 757673105447744466510940487698)) (.fork (leaf 80823165411331) (leaf 16512158879041675419))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571545) (.fork (leaf 56498907) (leaf 124802288148579))) (.fork (leaf 133) (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)))) (.fork (.fork (leaf 478410187567) (.fork (leaf 37933755179011) (leaf 131403384971311))) (.fork (.fork (leaf 135804653068439) (leaf 70926889590897)) (.fork (leaf 4407751) (leaf 136904835899593))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨(incC true 31 62 11 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55990941) (.fork (leaf 442032743119) (leaf 57826173))) (.fork (.fork (leaf 134702322065461) (leaf 4587993)) (.fork (leaf 4587979) (leaf 121506840682651)))) (.fork (.fork (leaf 466194883345) (.fork (leaf 4456897) (leaf 4243813))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)) (.fork (leaf 451160662759) (leaf 139105066262651))))) :=
  ⟨⟨⟨(monoC true 18 7 (by decide)),⟨(incC true 7 14 4 (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 23 47 8 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 58384765) (leaf 1228113899115955198964373520496))) (.fork (leaf 470624609051) (.fork (leaf 97318524526737) (leaf 136904298930389)))) (.fork (.fork (leaf 89619526868995) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 139104127590573) (leaf 102814874558491)) (.fork (leaf 463107498759) (leaf 4456929))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(endC h 61 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 26 52 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72020360470531) (.fork (leaf 95119232573485) (leaf 138004481400955))) (.fork (leaf 4243757) (.fork (leaf 886434585716887172541300916262) (leaf 4440549)))) (.fork (.fork (leaf 55417431) (.fork (leaf 4555189) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 84122371432583) (leaf 53188935)) (.fork (leaf 4334095) (leaf 822053845287203942044074016780))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57252663) (.fork (leaf 141304224751857) (leaf 120406925860891))) (.fork (leaf 119311039013061) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)))) (.fork (.fork (leaf 56335047) (.fork (leaf 124801751228515) (leaf 54319569))) (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109))))) :=
  ⟨⟨⟨(monoC true 25 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 20 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54628696190) (.fork (leaf 55810695) (leaf 4473271))) (.fork (.fork (leaf 440556167885) (leaf 29140078338053)) (.fork (leaf 139104933028021) (leaf 123708011454621)))) (.fork (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 51132995575837))) (.fork (.fork (leaf 99513654517813) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 132506252353681))))) :=
  ⟨⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),⟨(monoC true 17 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 27 55 9 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119339) (.fork (leaf 4211027) (leaf 1247918824308831417896466317432))) (.fork (leaf 4243797) (.fork (leaf 140204578791547) (leaf 124808731320451)))) (.fork (.fork (leaf 50467438656) (.fork (leaf 128108474425541) (leaf 116008879808643))) (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 4407687) (leaf 911196409186092210184164016176))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 467671458581) (.fork (leaf 131404458745903) (leaf 141304358969585))) (.fork (leaf 26941189365801) (.fork (leaf 62129722662957) (leaf 460154348287)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 96216999387271))) (.fork (.fork (leaf 54155709) (leaf 136905775440055)) (.fork (leaf 4571565) (leaf 4465183))))) :=
  ⟨⟨⟨(incC true 24 49 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 118210990497927) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 4555249)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 132504104607917) (leaf 123709622395033))) (.fork (.fork (leaf 16476112489837125755) (leaf 56695539)) (.fork (leaf 127008962797667) (leaf 54712833))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4309289) (.fork (leaf 137997233135739) (leaf 95118829920301))) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 135805324288227) (leaf 100615985504407)))) (.fork (.fork (leaf 42280214599) (.fork (leaf 4440541) (leaf 67627683438643))) (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 141303956250849)) (.fork (leaf 128107668971721) (leaf 16223858129850556443))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 140200686117023))) (.fork (leaf 124801482776643) (.fork (leaf 1188499817268455151218130681952) (leaf 931005867666333557035696324664)))) (.fork (.fork (leaf 4456951) (.fork (leaf 478275953455) (leaf 132506789388489))) (.fork (.fork (leaf 55974555) (leaf 101717107974297)) (.fork (leaf 43891023967) (leaf 95118293082253))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 441898509007) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787))) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4506059) (leaf 140203773255855)))) (.fork (.fork (leaf 466060649233) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 4473337))))) :=
  ⟨⟨⟨(incC true 7 14 3 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 23 47 7 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384753) (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699))) (.fork (leaf 124807791796355) (.fork (leaf 50064736314) (leaf 4588003)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 55237185) (leaf 40266702889))) (.fork (.fork (leaf 139103322218709) (leaf 109411541508227)) (.fork (leaf 4440477) (leaf 57072417))))) :=
  ⟨⟨⟨(endC h 55 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),⟨(monoC true 14 5 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 131403384938543) (.fork (leaf 56154801) (leaf 45099130993))) (.fork (.fork (leaf 123710025179345) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 57990033)))) (.fork (.fork (leaf 4489645) (.fork (leaf 1257824460501553204927940493436) (leaf 53286355050))) (.fork (.fork (leaf 55630449) (leaf 1084509830141125496230477217846)) (.fork (leaf 66524279136309) (leaf 140202833862863))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel)),⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489713) (.fork (leaf 123705863954585) (leaf 67626072694811))) (.fork (leaf 1267728283084220674327277469824) (.fork (leaf 119311307448473) (leaf 127008827564131)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4227369) (leaf 4325753))) (.fork (.fork (leaf 4440571) (leaf 454113813233)) (.fork (leaf 767577834835439091427274276902) (leaf 1178586625400023222798062420060))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67627817787491) (.fork (leaf 822053844696854088489839919116) (leaf 141304224686305))) (.fork (leaf 4424089) (.fork (leaf 461630923525) (leaf 58219437)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 457335431929) (leaf 4571575))) (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 30239724216359) (leaf 131405666967751))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),⟨(incC true 20 41 7 (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),⟨(incC true 17 35 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104664461493) (.fork (leaf 123708011454617) (leaf 577))) (.fork (leaf 4563499) (.fork (leaf 4522395) (leaf 56875785)))) (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 133606435217507) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 138005018534011) (leaf 125908377215173))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134705544192197) (.fork (leaf 4440501) (leaf 4505991))) (.fork (.fork (leaf 4260209) (leaf 141304358904033)) (.fork (leaf 62125695688749) (leaf 86322064891931)))) (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 106115557138605) (leaf 46173003905))) (.fork (.fork (leaf 443777786579) (leaf 123710025113807)) (.fork (leaf 124806046703747) (leaf 58039191))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 643) (leaf 53762445))) (.fork (leaf 54429248413699) (.fork (leaf 138005287166179) (leaf 123705863938201)))) (.fork (.fork (leaf 57629541) (.fork (leaf 99509896421429) (leaf 4465183))) (.fork (.fork (leaf 4506057) (leaf 464584073995)) (.fork (leaf 29139004465157) (leaf 47380054034))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 132506252353737))) (.fork (leaf 137997098901595) (.fork (leaf 836910939368709853920291733522) (leaf 62129454243913)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 633) (leaf 437468783299))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4276569))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 119311441666201) (leaf 89619258433539))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 132507057823917)))) (.fork (.fork (leaf 87421711769627) (.fork (leaf 56515293) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 54499815) (leaf 123709085573321)) (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),⟨(monoC true 21 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 7129) (.fork (leaf 85218258296859) (leaf 106115288703129))) (.fork (.fork (leaf 33538661785629) (leaf 980510172086854270676569718796)) (.fork (leaf 4473333) (leaf 473711993635)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 56924943) (leaf 4489665))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4555257))))) :=
  ⟨⟨⟨(limitC h true),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4588025) (leaf 4211067))) (.fork (leaf 4522433) (.fork (leaf 46734412128261) (leaf 4489617)))) (.fork (.fork (leaf 4243765) (.fork (leaf 138003676356763) (leaf 83022725570691))) (.fork (.fork (leaf 466329117457) (leaf 16084282273381965851)) (.fork (leaf 56007327) (leaf 136902151184565))))) (.fork (.fork (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (leaf 56628540203047) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (leaf 141304224768221) (.fork (leaf 4506053) (leaf 62129454243881))) (.fork (.fork (leaf 52615184480) (leaf 131407143526599)) (.fork (leaf 42548682827) (leaf 470490374939)))))) (.fork (.fork (.fork (.fork (leaf 107211444477955) (.fork (leaf 1129071441495734758279360872520) (leaf 139104396091565))) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 54516201) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 72018749857795) (.fork (leaf 138005018271867) (leaf 121510599237829))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473269) (leaf 41206341687))))) (.fork (.fork (.fork (leaf 4292977) (.fork (leaf 57236277) (leaf 141304358904001))) (.fork (leaf 59930162339885) (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072)))) (.fork (.fork (leaf 56318661) (.fork (leaf 103915996946589) (leaf 689))) (.fork (.fork (leaf 123709890961569) (leaf 113811198713999)) (.fork (leaf 124806583574659) (leaf 475457037097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4588029) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630)))) (.fork (.fork (leaf 440421933773) (.fork (leaf 66528440279127) (leaf 138005018599635))) (.fork (.fork (leaf 106113677893777) (leaf 472101184289)) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))))) (.fork (.fork (.fork (leaf 99509627953189) (.fork (leaf 4538825) (leaf 120409073868827))) (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 4399639)))) (.fork (.fork (leaf 125909316427875) (.fork (leaf 114908697043081) (leaf 54860307))) (.fork (.fork (leaf 95119231787051) (leaf 123709085524113)) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)))))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (.fork (leaf 4407763) (leaf 124807926014083))) (.fork (leaf 130307766132963) (.fork (leaf 85222285795459) (leaf 452503003883)))) (.fork (.fork (leaf 601) (.fork (leaf 109412615250051) (leaf 4506095))) (.fork (.fork (leaf 467537224469) (leaf 119310502125765)) (.fork (leaf 67627146567755) (leaf 673))))) (.fork (.fork (.fork (leaf 4571533) (.fork (leaf 44535523155985) (leaf 4506029))) (.fork (.fork (leaf 4538837) (leaf 113812943986823)) (.fork (leaf 455724622579) (leaf 42817151055)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 4506097) (leaf 106113677910161))) (.fork (.fork (leaf 470893077275) (leaf 67626072629275)) (.fork (leaf 136903762026649) (leaf 107213323526147)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243787) (.fork (leaf 102815008776219) (leaf 141304358510783))) (.fork (leaf 4563499) (.fork (leaf 54696447) (leaf 4260137)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 58384681) (leaf 97318390046765))) (.fork (.fork (leaf 51809779796) (leaf 56630687899719)) (.fork (leaf 4588005) (leaf 55450203))))) (.fork (.fork (.fork (leaf 42145980485) (.fork (leaf 1178595087991454503742496931932) (leaf 110511187370119))) (.fork (leaf 122606218076303) (.fork (leaf 57285435) (leaf 851768032564776548909739212824)))) (.fork (.fork (leaf 141304224686273) (.fork (leaf 119311441764505) (leaf 4456857))) (.fork (.fork (leaf 56367819) (leaf 106115691307167)) (.fork (leaf 124801751244899) (leaf 54352341)))))) (.fork (.fork (.fork (.fork (leaf 4587983) (.fork (leaf 62127843418129) (leaf 1242968575382764907675556429942))) (.fork (leaf 476933612333) (.fork (leaf 140204578889951) (leaf 1124119076801887445821395845190)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 43756789853) (leaf 4407775))) (.fork (.fork (leaf 53926305) (leaf 139104664330421)) (.fork (leaf 123708011454609) (leaf 4538779))))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (.fork (leaf 450892194535) (leaf 4424185)) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 4571585) (.fork (leaf 49796268086) (leaf 4506083))) (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 134702591025205) (leaf 138003407790235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 57056031) (leaf 15940131898786537499))) (.fork (leaf 44964896879) (.fork (leaf 4440533) (leaf 4587973)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 55614063) (leaf 1084509830362486425114991837238))) (.fork (.fork (leaf 31339772813353) (leaf 53565813)) (.fork (leaf 88521357598865) (leaf 57465681))))) (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 4325683))) (.fork (leaf 703197093815532109814848192524) (.fork (leaf 16480603444543774819) (leaf 120407060602907)))) (.fork (.fork (leaf 56548065) (.fork (leaf 4489697) (leaf 54663675))) (.fork (.fork (leaf 732911281978543932467369525284) (leaf 123709085573265)) (.fork (leaf 4276601) (leaf 72022507954179)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 4243837) (leaf 51407077454))) (.fork (leaf 453979579121) (.fork (leaf 851768033450251791294590943256) (leaf 141304224751841)))) (.fork (.fork (leaf 62125695672361) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))) (.fork (.fork (leaf 106115691372719) (leaf 113811198697607)) (.fork (leaf 58203051) (leaf 457201197817))))) (.fork (.fork (.fork (leaf 55528894341157) (.fork (leaf 136905641205941) (leaf 106113677861009))) (.fork (.fork (leaf 57662313) (leaf 4530727)) (.fork (leaf 1134023806189555049689116655690) (leaf 140203907735727)))) (.fork (.fork (leaf 4440475) (.fork (leaf 464852542219) (leaf 48051224604))) (.fork (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392)) (.fork (leaf 137997233119323) (leaf 4243795))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 58384725) (leaf 140204578660475))) (.fork (leaf 70926889607261) (.fork (leaf 50601672770) (leaf 99516339658901)))) (.fork (.fork (leaf 1079557465668652625655670014100) (.fork (leaf 139103322218653) (leaf 57105189))) (.fork (.fork (leaf 141304358969569) (leaf 68727060930605)) (.fork (leaf 15940171481205268579) (leaf 56187573))))) (.fork (.fork (.fork (leaf 138001260109979) (.fork (leaf 45636067449) (leaf 69823216672815))) (.fork (leaf 113809185431687) (.fork (leaf 443643552467) (leaf 124805644050563)))) (.fork (.fork (leaf 58022805) (.fork (leaf 4235779) (leaf 96214716899371))) (.fork (.fork (leaf 135804653084887) (leaf 127007083520135)) (.fork (leaf 53823291506) (leaf 641)))))) (.fork (.fork (.fork (.fork (leaf 69827109511271) (.fork (leaf 4588017) (leaf 88521223381137))) (.fork (leaf 57613155) (.fork (leaf 22541129293829) (leaf 132503030833297)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 4456905) (leaf 16228415060087103611))) (.fork (.fork (leaf 464449839883) (leaf 129207986053219)) (.fork (leaf 137997098901619) (leaf 1158785629363652716749034520660))))) (.fork (.fork (.fork (leaf 70927023825015) (.fork (leaf 4391271) (leaf 52212482138))) (.fork (leaf 631) (.fork (leaf 110511187435657) (leaf 437334549187)))) (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 4407711))) (.fork (.fork (leaf 4506031) (leaf 4227417)) (.fork (leaf 141303956250817) (leaf 123709622509721))))))) (.fork (.fork (.fork (.fork (.fork (leaf 76425118900227) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (leaf 4538777) (.fork (leaf 105015642808479) (leaf 124801482776611)))) (.fork (.fork (leaf 4473335) (.fork (leaf 100617059360903) (leaf 58399683))) (.fork (.fork (leaf 11545476112387) (leaf 96218744217647)) (.fork (leaf 119307280507029) (leaf 136901614297269))))) (.fork (.fork (.fork (leaf 655) (.fork (leaf 53959077) (leaf 473577759523))) (.fork (leaf 99517816021045) (.fork (leaf 101716972740661) (leaf 83022322917507)))) (.fork (.fork (leaf 88521223397517) (.fork (leaf 56908557) (leaf 4424129))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (leaf 58384761)))))) (.fork (.fork (.fork (.fork (leaf 140204713140347) (.fork (leaf 4243835) (leaf 4555201))) (.fork (leaf 55530505150469) (.fork (leaf 4506001) (leaf 57729259741193)))) (.fork (.fork (leaf 101716973494325) (.fork (leaf 138003407855771) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 121506572230797) (leaf 4432411)) (.fork (leaf 16079778123998781467) (leaf 665))))) (.fork (.fork (.fork (leaf 4440461) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 100615985488007) (leaf 455456154355)))) (.fork (.fork (leaf 635) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 4538783) (leaf 57449295)) (.fork (leaf 106114751783085) (leaf 1129071441495703231432567619656)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (.fork (leaf 56531679) (leaf 54532587))) (.fork (leaf 114912858284177) (.fork (leaf 72019286728707) (leaf 138004481663099)))) (.fork (.fork (leaf 940910596906454227163330347068) (.fork (leaf 1119166712108040132263515553860) (leaf 55401045))) (.fork (.fork (leaf 615) (leaf 822053845287203943693542785036)) (.fork (leaf 141304358772929) (leaf 68726792233005))))) (.fork (.fork (.fork (leaf 16516627844052246619) (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885))) (.fork (leaf 124801482793059) (.fork (leaf 96217938911367) (leaf 54303183)))) (.fork (.fork (leaf 58186665) (.fork (leaf 141304358985975) (leaf 54494462076))) (.fork (.fork (leaf 457066963705) (leaf 4456887)) (.fork (leaf 645) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (leaf 40134925950981) (.fork (leaf 68725718556749) (leaf 569)))) (.fork (.fork (leaf 99509627953173) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 46732801122309)) (.fork (leaf 129208120270947) (leaf 114909770817677))))) (.fork (.fork (.fork (leaf 54876693) (.fork (leaf 132505178546321) (leaf 137997233119347))) (.fork (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928)) (.fork (leaf 58384717) (leaf 140204578857083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 98416693764227) (leaf 55253571))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 911196408632676376074215096368)) (.fork (leaf 4522397) (leaf 57088803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 56171187) (leaf 138001394393243))) (.fork (leaf 45501833335) (.fork (leaf 87420906365063) (leaf 443509318355)))) (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 58006419) (leaf 4440573))) (.fork (.fork (leaf 639) (leaf 4530727)) (.fork (leaf 123705863954577) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 4325661) (leaf 136904835801289))) (.fork (leaf 16480616639220310139) (.fork (leaf 120407194820635) (leaf 45631544647683)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 4588001) (leaf 4276521))) (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 51944013910)))))) (.fork (.fork (.fork (.fork (leaf 87421443301511) (.fork (leaf 454248047345) (leaf 629))) (.fork (leaf 4210999) (.fork (leaf 67627683438675) (leaf 122608365592731)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 16228362279233740827) (leaf 138004616012003))) (.fork (.fork (leaf 4473241) (leaf 461765157637)) (.fork (leaf 140200686117039) (leaf 124802288115811))))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 931005867666333555936184696888) (leaf 4407799))) (.fork (.fork (leaf 58383297) (leaf 105015105904687)) (.fork (leaf 140204578889919) (leaf 136905372803301)))) (.fork (.fork (leaf 55958169) (.fork (leaf 653) (leaf 111610833232003))) (.fork (.fork (leaf 53942691) (leaf 56628003282983)) (.fork (leaf 134705544077493) (leaf 99513654485013)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (leaf 42336097181701) (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)))) (.fork (.fork (leaf 55056939) (.fork (leaf 137996964552795) (leaf 4456953))) (.fork (.fork (leaf 58384743) (leaf 841863303177095435342177665044)) (.fork (leaf 139105067163771) (leaf 4596271))))) (.fork (.fork (.fork (leaf 4571537) (.fork (leaf 452368769771) (leaf 91819355463811))) (.fork (leaf 67627280851043) (.fork (leaf 15935627749403353115) (leaf 56138415)))) (.fork (.fork (leaf 136901614280857) (.fork (leaf 671) (leaf 4505997))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 140204444672231)) (.fork (leaf 473980461859) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 139105067180253) (.fork (leaf 57731273269289) (leaf 455590388467))) (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 123710025162911) (leaf 53582199)))) (.fork (.fork (leaf 4456945) (.fork (leaf 106113677910169) (leaf 470758843163))) (.fork (.fork (leaf 136903762026697) (leaf 89620063739907)) (.fork (leaf 69826438291503) (leaf 16476099295160590435))))) (.fork (.fork (.fork (leaf 125909315919971) (.fork (leaf 4522465) (leaf 54680061))) (.fork (leaf 4301323) (.fork (leaf 58384669) (leaf 4407803)))) (.fork (.fork (leaf 4268551) (.fork (leaf 1119161876109595754168954421316) (leaf 4506085))) (.fork (.fork (leaf 55433817) (leaf 110510650499207)) (.fork (leaf 435857973953) (leaf 122606218076311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809))) (.fork (leaf 4243739) (.fork (leaf 812149115899509319876720771140) (leaf 56351433)))) (.fork (.fork (leaf 54335955) (.fork (leaf 4506063) (leaf 476799378221))) (.fork (.fork (leaf 96218744414255) (leaf 70927023808625)) (.fork (leaf 136904835915977) (leaf 55827081))))) (.fork (.fork (.fork (leaf 43488321625) (.fork (leaf 1183547452611514839356069757022) (leaf 85221614641283))) (.fork (leaf 136905641074869) (.fork (leaf 123705863905425) (leaf 472369652513)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 38655893521) (leaf 1168690358751333830316596461656))) (.fork (.fork (leaf 132507191861423) (leaf 4489627)) (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (.fork (leaf 990414902064898750246649135120) (leaf 55024167))) (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 117110136316053) (leaf 452771472107))) (.fork (.fork (leaf 4424117) (leaf 4473223)) (.fork (leaf 53002939) (leaf 467805692693))))) (.fork (.fork (.fork (leaf 141304358969537) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 138001260044443)))) (.fork (.fork (leaf 681) (.fork (leaf 475322802985) (leaf 66528440164439))) (.fork (.fork (leaf 4522493) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524279119913) (.fork (leaf 53746059) (leaf 138005152948451))) (.fork (leaf 106113677893785) (.fork (leaf 4555265) (leaf 99513654485043)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 4473289) (leaf 16223910910703919227))) (.fork (.fork (leaf 56711925) (leaf 47245819920)) (.fork (leaf 133606032564323) (leaf 4374825))))) (.fork (.fork (.fork (leaf 137997098901611) (.fork (leaf 70927023825007) (leaf 4440517))) (.fork (leaf 66528037642343) (.fork (leaf 100615582834823) (leaf 42414448713)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064))) (.fork (.fork (leaf 141303956119745) (leaf 757673105447744466510940487698)) (.fork (leaf 80823165411331) (leaf 16512158879041675419)))))) (.fork (.fork (.fork (.fork (leaf 4571545) (.fork (leaf 56498907) (leaf 124802288148579))) (.fork (leaf 133) (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)))) (.fork (.fork (leaf 478410187567) (.fork (leaf 37933755179011) (leaf 131403384971311))) (.fork (.fork (leaf 135804653068439) (leaf 70926889590897)) (.fork (leaf 4407751) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 55990941) (.fork (leaf 442032743119) (leaf 57826173))) (.fork (.fork (leaf 134702322065461) (leaf 4587993)) (.fork (leaf 4587979) (leaf 121506840682651)))) (.fork (.fork (leaf 466194883345) (.fork (leaf 4456897) (leaf 4243813))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4424081)) (.fork (leaf 451160662759) (leaf 139105066262651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 58384765) (leaf 1228113899115955198964373520496))) (.fork (leaf 470624609051) (.fork (leaf 97318524526737) (leaf 136904298930389)))) (.fork (.fork (leaf 89619526868995) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 139104127590573) (leaf 102814874558491)) (.fork (leaf 463107498759) (leaf 4456929))))) (.fork (.fork (.fork (leaf 72020360470531) (.fork (leaf 95119232573485) (leaf 138004481400955))) (.fork (leaf 4243757) (.fork (leaf 886434585716887172541300916262) (leaf 4440549)))) (.fork (.fork (leaf 55417431) (.fork (leaf 4555189) (leaf 1178595087880760525202285363292))) (.fork (.fork (leaf 84122371432583) (leaf 53188935)) (.fork (leaf 4334095) (leaf 822053845287203942044074016780)))))) (.fork (.fork (.fork (.fork (leaf 57252663) (.fork (leaf 141304224751857) (leaf 120406925860891))) (.fork (leaf 119311039013061) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)))) (.fork (.fork (leaf 56335047) (.fork (leaf 124801751228515) (leaf 54319569))) (.fork (.fork (leaf 62127843418185) (leaf 1242968575345848894931856703606)) (.fork (leaf 125906229502117) (leaf 476665144109))))) (.fork (.fork (.fork (leaf 54628696190) (.fork (leaf 55810695) (leaf 4473271))) (.fork (.fork (leaf 440556167885) (leaf 29140078338053)) (.fork (leaf 139104933028021) (leaf 123708011454621)))) (.fork (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 51132995575837))) (.fork (.fork (leaf 99513654517813) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 132506252353681))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119339) (.fork (leaf 4211027) (leaf 1247918824308831417896466317432))) (.fork (leaf 4243797) (.fork (leaf 140204578791547) (leaf 124808731320451)))) (.fork (.fork (leaf 50467438656) (.fork (leaf 128108474425541) (leaf 116008879808643))) (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 4407687) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 467671458581) (.fork (leaf 131404458745903) (leaf 141304358969585))) (.fork (leaf 26941189365801) (.fork (leaf 62129722662957) (leaf 460154348287)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 679) (leaf 96216999387271))) (.fork (.fork (leaf 54155709) (leaf 136905775440055)) (.fork (leaf 4571565) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 118210990497927) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 4555249)))) (.fork (.fork (leaf 123708011454623) (.fork (leaf 132504104607917) (leaf 123709622395033))) (.fork (.fork (leaf 16476112489837125755) (leaf 56695539)) (.fork (leaf 127008962797667) (leaf 54712833))))) (.fork (.fork (.fork (leaf 4309289) (.fork (leaf 137997233135739) (leaf 95118829920301))) (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 135805324288227) (leaf 100615985504407)))) (.fork (.fork (leaf 42280214599) (.fork (leaf 4440541) (leaf 67627683438643))) (.fork (.fork (leaf 1025081454921766890906921844766) (leaf 141303956250849)) (.fork (leaf 128107668971721) (leaf 16223858129850556443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 140200686117023))) (.fork (leaf 124801482776643) (.fork (leaf 1188499817268455151218130681952) (leaf 931005867666333557035696324664)))) (.fork (.fork (leaf 4456951) (.fork (leaf 478275953455) (leaf 132506789388489))) (.fork (.fork (leaf 55974555) (leaf 101717107974297)) (.fork (leaf 43891023967) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 441898509007) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787))) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4506059) (leaf 140203773255855)))) (.fork (.fork (leaf 466060649233) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 58384753) (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699))) (.fork (leaf 124807791796355) (.fork (leaf 50064736314) (leaf 4588003)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 55237185) (leaf 40266702889))) (.fork (.fork (leaf 139103322218709) (leaf 109411541508227)) (.fork (leaf 4440477) (leaf 57072417))))) (.fork (.fork (.fork (leaf 131403384938543) (.fork (leaf 56154801) (leaf 45099130993))) (.fork (.fork (leaf 123710025179345) (leaf 443375084243)) (.fork (leaf 62127843434573) (leaf 57990033)))) (.fork (.fork (leaf 4489645) (.fork (leaf 1257824460501553204927940493436) (leaf 53286355050))) (.fork (.fork (leaf 55630449) (leaf 1084509830141125496230477217846)) (.fork (leaf 66524279136309) (leaf 140202833862863)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489713) (.fork (leaf 123705863954585) (leaf 67626072694811))) (.fork (leaf 1267728283084220674327277469824) (.fork (leaf 119311307448473) (leaf 127008827564131)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4227369) (leaf 4325753))) (.fork (.fork (leaf 4440571) (leaf 454113813233)) (.fork (leaf 767577834835439091427274276902) (leaf 1178586625400023222798062420060))))) (.fork (.fork (.fork (leaf 67627817787491) (.fork (leaf 822053844696854088489839919116) (leaf 141304224686305))) (.fork (leaf 4424089) (.fork (leaf 461630923525) (leaf 58219437)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 457335431929) (leaf 4571575))) (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 30239724216359) (leaf 131405666967751)))))) (.fork (.fork (.fork (.fork (leaf 139104664461493) (.fork (leaf 123708011454617) (leaf 577))) (.fork (leaf 4563499) (.fork (leaf 4522395) (leaf 56875785)))) (.fork (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 133606435217507) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 138005018534011) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 134705544192197) (.fork (leaf 4440501) (leaf 4505991))) (.fork (.fork (leaf 4260209) (leaf 141304358904033)) (.fork (leaf 62125695688749) (leaf 86322064891931)))) (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 106115557138605) (leaf 46173003905))) (.fork (.fork (leaf 443777786579) (leaf 123710025113807)) (.fork (leaf 124806046703747) (leaf 58039191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 643) (leaf 53762445))) (.fork (leaf 54429248413699) (.fork (leaf 138005287166179) (leaf 123705863938201)))) (.fork (.fork (leaf 57629541) (.fork (leaf 99509896421429) (leaf 4465183))) (.fork (.fork (leaf 4506057) (leaf 464584073995)) (.fork (leaf 29139004465157) (leaf 47380054034))))) (.fork (.fork (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 132506252353737))) (.fork (leaf 137997098901595) (.fork (leaf 836910939368709853920291733522) (leaf 62129454243913)))) (.fork (.fork (leaf 118207768879239) (.fork (leaf 633) (leaf 437468783299))) (.fork (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)) (.fork (leaf 57432909) (leaf 4276569)))))) (.fork (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 119311441666201) (leaf 89619258433539))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 62129856897071) (leaf 132507057823917)))) (.fork (.fork (leaf 87421711769627) (.fork (leaf 56515293) (leaf 1188490447982663666200514658400))) (.fork (.fork (leaf 54499815) (leaf 123709085573321)) (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527))))) (.fork (.fork (.fork (leaf 7129) (.fork (leaf 85218258296859) (leaf 106115288703129))) (.fork (.fork (leaf 33538661785629) (leaf 980510172086854270676569718796)) (.fork (leaf 4473333) (leaf 473711993635)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 56924943) (leaf 4489665))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4555257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281878,3961659608259595000986059673644,127596536630518583347,8451416384296620163979120695,8451416384296690532723298361,147384471652,109803245669,8313575523995877288760840312,4476666848432160529054060122234,4476647504438383016675815592059,36775956604,38923702397,45366939774,49125494911,52884050048,53420986497,53957922946,54494859395,55568732292,56105668741,56642605190,57179541639,58253414536,59327287433,59864223882,62548906123,64159715468,64696651917,66307461262,66844397711,68992143504,7933077041267435314578821265,7959673704446862335775182994,1901354979476,1907260625045,127989809984170758295,15624128417435810,15575371702440099,1038482444534174224814246,8451416384314775299976958146,303476245283290184458277063,1761687081164,120540664014,146312696015,150605435088,148996395217,93546141322454630607524528180994954336668687929557,133428187351,149531693272,4375833734901535458081057751378220388570,118260847290719539420,103009051139467647226077,121467608145554378979,121503834853592469733,252573684006177816238196290913606439142,8153984033592630577723019497,4482700129461215894136961126892461297899,148461097201,1840079802611,8315993375545137908655853815,3644632100508856551023087980800,328339924373105307060460657119346495745,15324652449206533,1797660381448,1803565961481,129130860810,15320253865824523,1798198038807,150605697309,148997968158,126769088193474859296,567164715057864448183450861143331107,1846523040036,121503641340619854119,1834710438184,15223485031092532,337644682622688423273093138116352282933,121467801659600867638,15421421283807544,148459786558,123125328636371276095,15131114779873600,119089606531404501315,126764729727234609476,38682501290526603175637321275183071092642122,4721985020816235739213540194724495855950,32129357318943664109058115315831119,3268289863133344097525284802896,70581075010332554258768285503828,1051739546661867618931032,567179788214572678761046820105851232,147386044769,309730488805481682230601140518833459555,15025548778312040,199394179373058743697148950166381138296,122296565148254540156,127161046494980149630,1051739115552189626388863,8398524109233535368553402752,8345329897430965788102201729,126372767029025149314,8371927150906203168004215171,8121673306050084797419721092,8148270264377416997968908677,27585295333006009325259093646643590,38682441475266792854423040603865357403099536,1051738754028333201691040,128386126751916298659,8451413137669663191098036646,45110495644783211040979675639320999,1041729071504341245628844,121503834854666342830,126764681347112178095,123918058929422537137,4971874301383395579727426818482,124314230557874655667,8451413137669733559842214324,121936281575574475189,150607008182,127161042247548441015,3367337155829698736964179202488,68800059097207241285037682954682,2439272292007333915841851488161085662433732,69235813985132034476676201386438,8533844405090736984523903434,1870148243915,41945271053836209382297112546185677,69235813985132070505473220350415,70581075010332608579074835452371,225985960004830868458990729612585734612,244587119903656015021492240195308130774,15623750214062553,271179793743935201531046476141237637601,145237971427,69235813991036703948119510979048,4736615763168766612058005986942802563562,4692738435204877347167925724912848835051,120540926444,36429030089346940816746071636840941,536111811079938383627946955227894255,297762730898501753850008625134205669873,145237185010,135576195571,69235815202176403069772645077493,69235818830280045900932190638584,556454097479853888920286496629559807]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 11293970442811989978873150211680621742487492104636668702800704113115244801452079678194644645532848843100241330561002748445487728213701884281877596609319813158742099235876829194301754198539774673794031303016193042430466043109935327515520153608541393048039434378984565846497892956384846153160730662381340950951326345168585661423799164602041991626218301611000682010862580284794944732165093108136390966308641051100234353563170254942112649963918906900092546356362984987168334679096792131353699718685795738556673075078968808931979528376906327938252854305652296964391619267531495705466032775487455265397293176280534986134917357293001451463984724521988438278852472949708843154160624141541941176381811173332252272936416249670208721405521570436283720365729799410207466709991654143710947067813626512931799616709464529954084018253334984122862782188845346077237244830743525248189211590256065964785637595048199648128987889781153085852552437993855929122838914186941899309266212884873065871190747179693805355746619733306199118981942855264202263071845746910788322061090410065480155037916524093625593162602328381984404739913283905551393894982596809090659080953633497779241811772924808302099834689857102525290890910268409835194467803368485298960967156990208123055965661416784718440102306699665112963162560758026154237528558127965049588824579863443623712691764914367672032135130850303311181572331627050770453718502975126253416148623246283796095555863042046953599142332614228336567995961380458640071351559645283132387095154027356734765288724262767199584427581898009398263779517214312194955654031071539490417096816337654358849576461751905329684809430310165954651530588529419972835300458814377867323260017486737334166745079839069647217510074649169554903777464414569288629880783330883897171495138965088368664945291458598272780243516625948248498730644179571366073659289419976287162079068604557680492606529377330022397183668843313964480807023296124682934971378232382947722567420438041320001692578700170811914061299485833216779343626875226105364150273126707853864013321590088145766700755274563478977323547529358544112645106891833303114770196417637165581748122377649953175489949432197039928101345975127310180136731419543679942739273184208613871144156794832426805247494300193513789856259120730116232707715822442299521411704197416428779722291488828379486659560522515936629753671513044083414909210545280281622866938976970956778906364981346103164386225823613497450210831167834768244959354560791479193565398121672513799475854862546754521932720125710438548315988139601489782608877637100389911536898216872498713327869532674968605476372206493092916184151011459915503797655766373437360332549930317732323912225495521014097456488825119063619844718736600423824073129040572254454157076587121983929365438320298644837577150187970824416040935160630748464495852967418200858091892783812038602546246223431170212439394599241309392732618863133625372325429300422658092407357267975384863696357779299645429192794644878724078932427893595686331796387333207452644736337784622384500192279204200867484575846373665225148634143527815480585927816804390349098115790673751314130472758880696875872312408171288333911081706485472672051854234303011541403828912153963736119449111997547308400630471896490508249762801360974241482919870493811049287144366491185456960676722533985668240090450066633317218170654896438968745201537902231824261786826081483645069327722007591833867333578267787989234990564022203094410977771883737384364733333094927658)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [147387617796,297767761025218769955777777254577213963,121900248380509000205,4736713942984869075854294350433337348622,4446932103659464068746516369936,148457951764,1038482426519775446143521,297762730957926503398663511738679300642,1798197318183,1845984662098,1038482372476579113144915,1845986103893,1857798705750,140938351194,42269611266746657269405941041074780,271180036934751020713509114522490376800,244597423456874819511891398246761239137,1031694024579704590013028,36843219267795362675362925625846748806222454,244597423595527730689330853911855600247,4391787066999383715969717701349749133949,64987088914678026340640730747518,8451637450077511537241461378,4575714142308980677426222142086,4991683760158820886944415486599,25151445798269497118827035401327241,128386078372599272078,4510083166129307441068690157671433736872,124314375698778886864,147385455313,120541909714,36957532869591254176002578403624722832134869,4337971620718603565688125330134,421294367103650763676086441013646765377083013492206781189237248735,148459983584,123918058931033346786,4912455596463784758257938600675,297767842154853557047076794422966358757,303467979844908465599124202,69235813991036703948121926898411,8451637449356935600889205484,38682441475266792854423040459743572257477357,36347989608005851935649620457165550,2931588308253025844315112641264,27585869709377320450984302746440435,30506536735829361033118351235912436,40891873363221060489675868710015734,297762730957922875883280830919040045815,24015403004543931401038843736167160,297767842154864438117323086832750039802,297767842154857184562459473043582358267,1208811252490964544870084550594089490256643,38620193939783666787487944146785029,3644650234838908665829292249864,3248480404358026903089244672777,5070913132336882697309109883658,332327446071478709594743429250420478731,4674761435005335321266385851148,4991683760158784831759117456141,4991683760158820886948710454030,3723878398533908756920509666065,4516285765982939033117443494674,4516285765982939033116906623763,4516285765982812925730270483220,4635142517454610866996138087189,4635142516864261006841076126486,4991675297235325671585865274135,3723878398533872701730916668185,4338039321449963725853593113370,4338039321449945700459967353627,4338039320564501984921908876060,3406927058127680724413459469085,3406956073380423191234962264862,3961620920271913868842934473503,3961659608259595000986596545312,3961659605898141536976525071137,4575714140242945341170752361250,4912455596463820795857493037859,4912455596463820787054957564708,4912455596463820795857494086437,4912455596463820795851050586918,3367337155829644687171580990247,27585315112239720600590357585597224,89525584359738492650179589564653404568476220920620,1810011362093,1810548298542,1834173502255,1869611307824,1881960846129,1894310384434,44785719597174923942692205560664883,44461201043516497215909049540088628,44947978874004137306083783570953013,44948018492921392918648475729466166,44461379309302662587322272380752695,43812421430149504133847051557016376,45434994447018386152554990564086585,44786076203709068153779755927016250,38803181887362579871762539768573828396356411,2874808458382213145445595217498013557986108,578212002633638396551788109022761789,4736722380576216223084564762222084166462,356251520467025963930068595068208616255,38803245693227757678421519636638503999542080,146312172353,146312958786,44217812128272677170821682524656452,44217990394058842542234905365320518,44218069622222537542325996582736712,44218168734806821381909232891007818,4331965884616519511943952929877265584973,139865723726,139865789263,139865985872,139866051409,2836760639152245844196677129530331121488723,42269433000960491897992718200410965,42269690494910352269497032258491223,42269789607494636109080268566762329,138791326554,138792244059,145238496092,145238889309,145239282526,145240068959,43893095480028267547037878207058785,43893650181148394655126076870431587,150606680932,45516064608692549449367529447625574,144159576935,147387552616,44542132587345121000604190248211306,44542588175880964269109152603313004,148458935149,148459656046,148459852655,148461032304,44866651141003547727387346268787570,44867027501375695995801217406473076,44867086978116139380684467528078198,148998230903,148998493048,45029366006368604359283886634177401,140939924346,140940972923,142012093308,547221897164575450549104420306555773,125503519517135868799,125539552712201343873,126296249811261002627,126332283006326477700,69235813992955435547764557419399,304718471399322705080992301718205494889761837961,127989809983096886154,8615846824533484254498001803,118693294010553799564,123125280256248845198,20317609429279782824984797140168555650170157558516519825,36843219267795729181776880734129774940722069,554523564621892117937061686239761303,554523564621893003380777224298435481,308643500555585767984201826250831610189204001691,124710789224084607900,125539504332078912414,4586521565243464228630873813984763253665,125503519518209741730,125539552713275216803,4601143073207005451210001295472451392422,4586521565253371375722615702271308927913,127125013299914675115,127989761602974454700,8533633080181671171888518062,121467801658526995376,119053577583770801074,119089610778836276148,120710959421247787957,4391782442639704644331782232165142598582,7991968198422224904444122040,543652193074331871110774166021542842,4480842665706300445919923415261466694588,36472992052585609469737219363277668569781184,3049092192575986951805936803254530428998594,2967424424514961720574726897470906058249157,3010980567480841843898038847222172389315528,4476666850645913948481252332490,4476665639506340921022762554316,44217673442720059681730677082297294,45515747657353766588863301164602320,44866710550036913135296989123449810,27422946905149826026989548906582997,304413576891686010984105447355374998488,38620203875944978200125131056845786,38620203875945421084130091742368732,38782482959815263049639263740990430,40080557174451331428278888808518623,297767842154864438117377160818630595552,297767842154864438560189097180766671841,26773998937976510772478590708945890,38782482959815115313539482408293348,36835133924361464179374987161998310,40729594281769365617581106337092584,40729594281769217737377141439009769,297767761342142300788023589052633584618,271180036934749811787599425701745005549,3005520094411442905564027346306787143685103,3005544026357473576047363135114132470993905,3049100169323353699370675084865398802060275,350930876480842275751744776046918570997,2967408469316297797656129390274429104002040,362234994638955640049776236956856423419,2967432401262328468139465179081774431310846,344288468485152262593692989071394214911]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 125366556878859912230600271955841684480523438459750676448222148554701962715246789523459977832946382313988246153992802587749396764409771232495157848529839876526871763562833993178834133928957604238952046783566547329598841252310883280840321663074095759466073802505438564254903561765740883960053150161628829157940521409871988812117078847677106580653967223392667275666425860600003493457525002921192812539476006381844182626467248262094542859510177438883854942902401376698411698398763619389977797117798247745789155362873005244356822215581844262832438170381859694291643787306407264206633895037057298838189862377754511701489809759539087290334903431878237370861479940445110948853242924546903702782431469923867736439020978471286401624464097134448918768964324940415350010569896255657246400322803833127252483722395145377879968076056731953293837553254530642327907527304792028639153482064285180427278622971346974695582929000189564547383984382009523419437023578512470376443405698599245546602296932641564174211723123585618823492845648465155001419375602175351905325514233348014156133898545232672837026219444900226578045277133597749621704398465389366271413255215390477538010255060271257982689610321834591104969441267986506608884564708219673295838833908676550053360099523577924002027661541874543070093609389422308525111670236744602610115082585063833009693296955100005345628192372346088588517766336124699699290587393673301729107203229735354652482664073315861105563072883929831208912274931143460224988066099861663436329019649615833938612486600047228051803591428531911613977480767816497154380661423457518819890810628480946808703092654755636804900374524246060595816037313451095049139538455344677288549082900293388717430259328600198108195121833936141708571691601217063079603186651894426107055862527905886474988030367214346630373741576784623349342107614764858941109395851280595630946527179506560386490061731373258941472833249836298246162953903532368604659423726731389578429450505472732288624200461680329621369934259490577967992776137193376339738945302222075107995808463161882604947705144970212062429418894602031775641695548085699287190839130536482876321575880902771233915532188350870332711025936603190416905080554773377955323379384919514761062472492624234924056170148792449457688017184210450580316660195346651798822921063857747195398862155763027729040615730228698280022712842206105663809041492587429890744862641187126993547052380049924411436611131387159455954065796944289284224874826866800883810226106685239966232735357876251215831740168622888155834402060979837878967474762199613862802524038242741470132106231245158395140142141410339926452345088046760147049573598796209706240789107231350832552902939188699248776456201667856399539455037697944914642148256172083552723918940289416329106734060121788890867162926051307318058036749905335788355978457825282538708495198717708577984533877659406112938229868189083562760089464872104326368823513717832316636171535822587537306931389512776996485108723086569518527945038984228251686378462704837785493092417136363253631921745240644506720726295907687943887613714994393266645753954446894529242326223345114752592982561883755502953811061113012207198601547327930180984914953501796882943336266265918227328496710160627572250291404554907812406024143957964650475713697628884264970012618096079550290753318760580219428324460317490125004808246564141019812919202075121587674679318246280640194628420657758501913424525809329020380886739584254996073458673260164844820742249886916694612654089235500922903502529599834477719483102224125524008419361465042314120635656710597209089767746249567381665588607178283684012844945137967777040627081767603388696923357084157020077187329096620567623934187770301023617288745301560448318146917945274503790785853445166595265202558689652193478116630062375598190232464)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2836744687442572381413774947629590805648385,2989207814126987973786964487987984642774020,6277775275733387951605949695092331403087179853724161774600,51427535046832368612803519966610141151365862663715139806041097,8207632574555659469516999989277182159923975186,2447661063330048512720323292452462393105861654451220,69909253375505328485190044750873,8533844406189608695457747995,69691375927705657841269740213286,271180036964486970131713954655714939943,8207183557138646914501284904,4391781874504449933250191764765804696624,220668398964775637378800500119395767346,1051738321682768973370427,4601143073207005451210001302069521159246,8615847119681389467405227089,220668398816215579109637179356989494354,29856974733472189069246165476152404,37676166691609778661589943282410315285894232,565232676908339335781865885956936820,36711272118320581805234073710489597460452473,64551319513739737081937863480442,30600755633355940208287539752824830126945647043871465400009338703879653777072024458376,294727666776302586976084801577652493384224445577,8534839054684247048303481999,20586999988186794763107722393654176715640777899501524112,1017796322570415821774348220733730021187127873902843025,20586999988186794763107722324325907738200638617626449046,2415139797050136243967188536940487385376172139451545,68297809619693227407303596332217601510976638589758493641774242,2529137504543196915683250124706406476207666854204588,40242836246231324307301269463536814,559878120758468183801602772959040692,1393962083591657975272665940582864705295542,366887455121130308600791643515655132344,36472992052585668895694808339989382037312697,559878120776602071095822210579633341,3644632099475280368362979759294,2439314167962716772951626198374783740023999,8425041082045989695397926080,8424816769656296485252338881,8478009210553350222332925124,658560318515705160008296009703722559315198462221194438,244587119903628209580067151134613476554,1041729107541934894617803,1048517509358860717888716,69909257002875335211928843457742,8507248038050211569595913426,8507248038050141200851735764,29856826167367962137818616701555925,4446978044907077190044716045527,38803181886794910097021160862064380637222105,308768000409546273543840592496211931698878584029,69909260629505039838295317288160,570911811031784087508575155484431587,5437342174301557785908100207844,38803245692984348953718776250015560152552680,266530984253918915104137694902042498281,570911811031784087796875900380321004,129130599663,570911811031785120832558426624693488,2967432401262328474184094277154920304841969,2967432401262328474184832146917868686906610,570911811031785120832488057880515829,70581019604872646338391249360122,4736718648513749867438674265843366761725,70581019604872646303198287336703,358907218764032633552238636511575151872,2603980011265027247874289103612081790124677924918532,297762730888598233683335595109912679685,11419114134967865321017102849302295969125111048,77833928138352648089725849784424674094278505141515,300704261040337002625323026223789403056925414668,64551319513739737081937863480589,2480176932105460650373977924332829638355048286229782,536106195756114299248672129610257688,300704130373903650740699571585753365428010325288,359572968685790736892893469039371949354,2967429076082324603288062675563905038325035,36429030089346940816746071636841772,70525617059532784101078759544995407638872422356273,35536663516926800410136914683991346,302755973175350010536819278022345731182902220085,317867902244478330172398832519661052210325755191,2221506862812869276928591581545175930639672,8609122225337674333951574607970674652257195332,568949567130793450269223302164747589,2989166602622789061416753136537548988519751,359574915797112685091926811352596944210,8615833542823565050775147860,302790409756201349773060059964295500717082383702,2529435344557651205417678301066281550817191323080025,4736604647715057388942800685714453140827,536331471165347834514038716812334428,36722161153980922197639522189756775942427999,8422398622869162047550100832,308768962960540679214244077505392085062929716592,123125231877737223537,20721134342739961807856332660203071829771311507367368050,646592081830620745672399137192118480239391419050759541,19784816083004881314003097252682906644946881571677377911,1886729591476471648450800918948306296348781313571793077468959945030435603256128656648131751570141451645,38802204917687013895478422843031132371424651,11245428567147088902752349559002618563362998512945902422681127589260,167569943760169691355381004410813752093386908653055734027661,20721134053108009951974941754012283573166836138152924564,8451637450077722649916708253,69909260629505039908664060515744,24015403003335005581428613681812897,11107083394542825270492648940867876836627977635,69907498015659915682935819310504,69235817621356081910089396622764,70580937397474190655024633320882,5395006947398554677759440548431757324078984678694575674812,70580937397621764607614309733826,297767761025215142440395098633961215427,271177359656683338692977124710313366980,1404432711124332048500238793076866577441546062493708084972721627,51297254307980299700174018021439049827707801816565116226718128892836490993301820894,128286295902298959486634775999704360115128482296085353781076052798611115492921981261799879965473344976922449404,581551186630493001262229099616065219942698826289019174729701825085621299109723980793034738667118854558255807463593996147856895]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 700270428159846106636693307986785214136317978952017958023089713098932192801437161088597842904291493927856718867120708347978724120905134041620683755616667826644010243492083269800885463935672268648437082162203675233241341465082467607859652108495275048824486374281760824250173790176343722896664727399283986863063929878989995499495908966270153633141461811452229415169323835638752502104940926833216889325391252350674221421538118877407137928852685193632478720408938666947432178126103755863674795772058080170122416436747341819557599293926547163457359029042594745689601270283492712494955805680868629529309009758956232311053499942652869284554590744133507338538972154678861890252982009746774297075891573593631868883588076428840524316951415883466793749919385943721497587814157118943278400079702816742885631019021664156910875555602548851004711906052865122393073735732278061913405817319970336167284847608729773179670620126599523524042121759417595293685748677551502315090184141361281693440237877858317349131823108974175565474185812284236897687089150598737506787566215739714696796780854103092314022812249610677784975080997974008039752051367858609060108806069190788991032596174267403280065595963088589434754711808302032263553515215623960488663556149458060808889298482117750616393469713921781570525948822865100178049371729707012263145445745978077069248921676111970561597908574509654382025055385908471845154656739364150760149866650396617784894090510488339751668371502476626452969264859367049042109980150587404047729011111541836797208234375567730647607166210447385282083627577340500173845822057815671515220549513435064959827922507957047468804866004959229574106707638833361098836742214906122891705792659107433058689901468339596321086174473850295288130590584579233494708473717487157460004992756148653903861852626969875599653628520768571789500450103699466032182404298845184346021148372020218929041145922344480943954801829653855743142412630060311883604787640898305257793380944995048403664600939311035334119521602543163805431533976724825763516043256184241625318791046122618593303809438578650229639899705900087120728386415224589076405310650162024691181204347987018100372435945597354261162785826987931112262538246970221711540094176570393749560005274370173177591701384377086087914494698590113934593885695907645587661153314160326224641215408854063785469957577798859899096893952361974605885160797129771914686048401416082456370520433839172508106739743938991975968868368711873207866864525481385531226103740241526669779727372576754126559629001786812927872415032373682832517926685111642023493009028693105203163157621254473500247359067152737109471658198122720838383837909110393419562977685940000119548606046187888908014740446583544488172809653403678010695985719821737666369266600906590674259731758192411570238632050836226885950994707716448190201881500682595910101545951057033882914962823407537147903225824305500667210271078598956436349599020180026932546196149387805477575851684724433679273441020743929660705503310362346560022681217838170268603110180073003368300492648328698371996813114882209546651158945496692694182966718523886886544545741811106791338474141081436212201968724769823984727968013450471431737690399787682577784763967169309519882263892444605757655519977353119746866139097412684069225902704063666991066081288263499688859636493855976132632007739655872011848304820676)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2221512845718262144488152022644055622817320,37484250253795169709482208823318057,32453915510864816127593618721707577,13364714111732348604591701054101844184423554263557134718600,20185907669395317475012784219724102091681090396104005357,1807715524806556623569712538094175615588172,4511928703728337118676194852062971926423,766329988865945770550812993391944846156845737807976346,673533403013184055913664534773994393347901601685968820,577745123977866449919271924361997419575657558409222071,314450011784517553241278430894765335436838454508989067646615016567259259281167329264530204748461796644379094176418265577058343723498313695,8507037007568299095548762080,673541077636455971288168831961857097387327856537507810,1017796322570415821774185911929627829851608266529937379,89890959818077196777534282937009072379996227508197,2576275316915785640454379007280907275775237052941637629710196099817155059569904605925617864684864057425630099324124199224064681669189458565097,67492160396071768033125246855233852553844372174818439190408334604350503742324682554303223900609694496715509536755,38389403069968033884639473106992696109236839907260899259812846169969525525209957164915646780917964779129832292307473373066014002092031]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1437128186466709112089388239086676345101319897863367168390411432776463605969931289036556654672452731659861706218647701083221436689779292054945623596136995839669359238107203544621661838613873239448759753405827810606929237829462195552080535169160813864272611135274128731433912834781372508772038785007993826797793958994770547785568817535706884510230449203517303166530604819226005036565956176469859872980912413775007182751890183381926529193838127718412576836787890360072808009081992171031938618966261752761270533215926342953739390463294828509720111475527484278772607057275066566853034445016777702384461653779265106515094971432245653663797034802180156548218633197147835070064171486290745170487997096286571635349511172898121264579067183467165870421936970916592336172113271464874251701943276111950640864329085275137065142921813872509387548782399716182211529249653488205685073633867812487387430334217697038016318843041085772996260915835821643802048010942689332071081161710734766345025226769729502312015388866792197380330963974832853334907236788903408434574440616558552313020051918914194305619007343868161166809992920866237563277856046372822971937647639418519511550297185798057676568346989300161207560372743674547732121168942844282989465795933316955186595762348503218016625837411709829859467111713381354969095394352705493806363080721068784774699777417262125780284384797925437911362107047592544354701937992575620143335486476518985633114284078707085511119932019040942160067141004873690013240665248657223958677864707829154541866341002615992329461078847534789848931848097699923447251256825789428293578490543105335384493623254595107761898870391832363544602812207312702568029748340125019584460257368692412519691025390207858489108754816657476917573263520479550389885565392577514722604239479613414874891003363582688451190370152703065100106957206580185624888135938890921238963699392198783385439965714718774712317431142557591097473341980475524254053510493823074278151063756558348122473871336403992519160579476213789529083823539241456751010256990459633650604940484816445401806396014224800924977307433694523841190139140637474437204058762248363840980181599749674755644809716982216040232491561606053292332660411002715437335445418247070024847896291287447070750913234087503875563900051394370072251609636108016882938866777665579772042907335611769416697854104785502527500251724802088634663319115522705665051964855708452903747664729205057526698400381915950678055464986929105648549340868322989235628624353795799815933503533145884023662947147255534779613425969499053252419695457491721997091626618857882575900374757164361722509978933535103669613797643104999470276973959838483752921842051247303632952431613717416024003606024279547146125706538042228881533663452957990068888948362561332480273144307320841896717807084429682756215456219321218123804981054950934881543365112438622147683681051955708050887903339913675352)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [578199712603116866558250497722914897,68297883191452541133802219690258592717845600927767585813010514,37212286064288032692953225855205247503407192,4762839094442987074771991005460831286456381248057285807002832647842829974813136715171724002903975809404981818104732929231065028701,559878120757253355600389289494288488,4601143073355558255924246935057416067221,2497266305552110165917420495691206671010538245429403,297767842768886324823196555219233151132,297767274564311812705121484557294508195,32454083909395933011165300513806512,12163225639456806666106807687321028589210034975736367388852,32453915531416259787036347383126199,2221506865165955644604127327856961644140730,40891873363220765323780489503054012,29856964829951874786206165306415294,1631358829650352800327723979126577397204865651989125381,2931567749430542671314674817391,2439314162932590058354257566241443509442940,218001829662727834747757170540064905608,783579138640497331161658700300682880529889253841421889302017463614932709043928971301518253566913455800968020698368293433687540199939763983194510,21726826342336205922723406171999488951297873624154912359646370735508721540551306284121221795448869385353330179742846409440837622436015218006006161,39139175329457977939168894865294561072199425621084262707317457955055513972337294755454648166992599493738070061233180677546903689337234,38644596311984993306193232948451290684790549871852684479991179089452440430042517688538743186013838015323017046980525190890984155748755,1661570917735331287219096642587485280662355103484911144869375613673057657385580992282435328400704687294732279873562656715415502586438152483871124,1689008160853342937690223961989964281396473641848177492874973672888515026183801588553023956259661159697504196260371894611957525810181897178945941,1661572035295557980846387144087905461615441548086575043617778675357595597781662189596432518316463559489010579683192032309021747253591968613243286,1649377705020886136192552779909025905733611086591790000059735093484058989426897480142837572601371793976667505733499037688336403598594748748765591,1682912113276233708990597281400944684408644855702448869844354943636284662402500431140223673317874149135610959095154772895221098649837103376079256,1670716665441335170709472415721644947573727949605999927537908300078210113651654524372631537687023511428989585335832402680929510327686067382229401,4823762012526696385651399520246944147939253854259658808298837102989080891195171885071493684143980696220588248925865504705398020507,39017177862751398093149882491454286562240029629810625592447499126310835421758159699119759251449162012489863829688410364367292392905116,313496019307292214295579342957017341954154783209197961429041893644962264740680265041661317467128704688715618202133595733145955518812101021,4671454717317447738163915754086762274958025118340160539476915369350772969348993988006169704661773762002733509205382399232034576801,319665597566037973105169615542962515699495075975587704860323543486176360849757899231455448245174797901299788749842844906459493084503841186,296142744764055777703756349852221299909096847402007343677886558080452272682145692922267003325230276970832230961645722347643462239960275363,2989183882505584794478062296932557248567718,319035490642062548138483437298894510503,1631355905219590851800692045249471660308529923433568682,4446990142873217510803502799276,571981209090611403115813015144058887793366629590716835780658071229299216846101849582745140310666472535710400148349225304955309,575617016918957770410048549338239128512422855347020382486723639603308448697901561984783680968084906602372151814486853775628718,3644646609242095474844290685359,2651891256759154807705656223045929233116840716261593973015072538190768506361320288996716453382819564601272364329418832151259115920434313402806,313496024868200792714156997116361219575110013612111197811276494771369863812658850062771253549915272773631393020301710984008159419063966141,536331471165348278983293135086524863,1038482426398829167843776,65442653266986685515460004387266,300738741176666288055924442640986344842340702659,362235157135993127840170233060392802756,36347989610424589054654002088647109,297767842471780715394705284837880633798,29856974733472189069246165207652807,1393934830928694497194470436540588578838984,9501211930951250987515362374830701215941925321,35536663515717579442617106156460490,78929697489089446493202874525394299325316730722763,40891873363220322565869724802783692,362233209648263652449639572424784386509,38944762012251705233224636356893134,1393962083348150193603015755314243567000015,93546141218987520819191039232415142353119843457488,3735443802899895044956975067483499771355669805160090991212077330854906504267176401,2472506591164674526294786343505337443062614201571796,126764632968600558037,69017936546041208619382311557590,4536115777825319220749055138264,362234994638950804198923845641690585562,26773998929514030035090420015405532,2874825740861632717858489833845911640447454,29856964820279730287415812662139360,8609073220688910203893560781285945665093638626,10036429807740212319986471497840957304743926244,1339479681550923615211037370300354762119654,1017796328190263517451947144930920323470850181652650472,122303256003417948548090835301592472042,528804409456555926625603736955886059,111512255454143377193592168605431765063396727586920981892404613361739750568315887241591617536569641133083466366371991438071581712641839013818791937284594,38268557044595090116174680987914749240775324199652199782117695990064029611659806955792739851423884281984322669828048110762169955621370,176312422495169856369604751423770619223393292744715565240696685959614005888562702587942425967623500893819669066530912310483114143097005011855818725884,4912451969686253803995791792639]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1169203991688233053247326755896150730009698319076245195285332160863794984623230428455081496069989095943843335761859084263131713381866146542677787417080973833450736647509499578663410499905134319122885417244667872455234067861244043167020104588869818592219362034233580318109271926885052866601398886672182302437151135274791355855843310889552107988664909613729282974010246887704022854273404164403983777911658416558081180753683592715898027258748913580042079139301941240453681902982064928222836106702431465187679677252654325543070246891567165104144585629112649213964022144459291387196243970406695777465694829397869171526627203797628245162488512912481383553044642223823535549869899462395105357998540130345560842406929440368168331261719145887581800705972522324029208315736927389446880655042919027206420026933590343901781629517176328010236292767701632376282621559042395602298163709603809117895594378556363398972993868323527507058348355088506039886737588105120170277932139603598800502597381542417146687359287655025864048398732769716888888536429328053836780858040899787361787541593763397779168943013719869580821169345070170217003339481152122068655088368820980213590384531689908761220997587904478338992789729638448885915846788648676706413431629907496713897398748758547798430592786453139464489173328118207554858567791525011365111684171099117484904803375490279568986558968819299705047159633852978644747056393698377276101526346502025546329119535684525920432033010317476868084231804280964363774744756602859743386101428889371417411279430940062865428135753396412662880137742226002633034940826366628217198762665247845847111884512604693656409240557982587888956219554033636505015022674693049967117704305395108963352214811951465059154252672694944782413594223427845248954898087573993282369071824485228630051755855535647995758127092454480229461287074411897531998576057623696094086002513260308205177872032474679742984678971699829572346607665877448593699225708417740054756180098550114871768027756129234969808338575030499004771663632415086996114695969643094719247962587668133735838954856161403584043292043300147649940320076741070928966590961989717359150106988087043655828858458381326190042195347424164787121918369046523181844178787080609182764053427754178655195657402859701974756543100067756293691415694048783664978155161930602461481537522737351160254560299874444702578234794663959428759949218748884550352805630179066555443981405780229757831531814683167269748468917433803566087906519377765136874957684100179107521289240882981729643944093188868624962888613611657231571502481271773765013618234826214214180689076329207932280809365218470020244272349412724028924085665729191268214740929342879613545269133461909569436187243887876757183419767072706134121983179996457535885118413584549971826971384097726957054980820270102114646418625928612027595068415428159320137258477323919182843320767266581003873598757570448062289203306114849869068177973898810853296598922616180797827275708110403615667828938557275469795825791951906672330205447264354163932370922489874736928493948720475325305892302726509255975141382433704454546015398537751113885273415045682070523274546808365376486967969275754661189701333557289251784888414509850634487823405387178705398292349)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [8533844848983805534306933249,94432987957617030951799189916349045625831927823788271578418325280527451055089448114839372844007359641876744095467359319861809020149127149304072003872255824206349,323717199973947152854136582321614651625625502119651753432172441861248299767687667086232912283888360582544959003574887901555974043290671632,39143768241303865544883666614369228201677654424083704527278868981036503194553584564016476513649798826927425244813276729364815609436694,4823762012607420017990733846466686347819593066831728464651568292693579288694242008308735663942755401009084227149161080730857609755,40891873363220322565889516012083740,4823762012526696385651399520246944147939253854259688454692515995825753047292323745646328256445536458329775211206500034635639134753,40242836246231619959664582663248418,323717188881915690887317236557334351430077348950508329956212734133370090207458034625410418405759093914314917762845793015402396966224763433,316585083893671599324908543924462496530264449529532490436705943345067449173852741643365347843432578702208949874005132361463014993755740723,323717205519965445807741220367768077145935951818217744599244853816818450286975993679420589556480222569091609962232656339247223493875571253,39516259085523408766175154194920200602961193267428967285607199714022692222589336886179318299608244513221568008589658542061327680117303,319628721047598008170859982337309257067523868522872466475341581131500274751769153721915083326178856710021197913307202992157806381074848312,24978201354536402393896881094274120902263282235,36722161153980922201277072979485267897457212,21038361724870503410903033823716170416843693866596980122368089388414685820165652695049614928028309808584742494010215714467562156159478423814773311,754669513489628402337462595350171884019003119260858193247033692343364590156,4393111345978286617377924576900336949847,39027224729773675872052289501282507574024799070111180534128285328700013678908988006205415880578102212776935348513864140142601224428148,169926091707460606776231285750294007925781082563127626327665489684892879429558443079842009832508544123132454975048766581217794732,4391787553836647415345817546775918123693,771384808683850715993581131166128928553615123352307886944480478547977740344455773832144696459002187562478226228959254492774952446553442213796589,2177945404314358443975103527089487587220209,4777731363459225822652452986486152474633718947886262527563013708209995206419283510090759090257071511423330524701760131604045470450,69691375927707477293315879181096,1392044698161444118954279398542437302147220242669631823992342837527493386903578186604761560665976015560651625474954985656761842768684,43893620459703576591626394214308658,8609073220688910203893560485921865504603773747,4824311515542867529519044412919983536996638670370049135466925126556567348291997668491005427138286248919622401808900829645744741172,177966327315993369410035935498297006084196956711412325406908624870737409827721679630923449038968822165629362269465217166222009075332149743517910014774,323717222155305862900628177265968526823159881689234898090004336261703930762417355870631286309483821867026780665090167534199529460260248379,66314163054643593228988987841341,177966217613538666495537012050808933179381653573231514598602624157937015419826116861623075232386447209265773702879159817501839865439966791357738097480,2221512845718262144489037520402789209742153,160052627692282950209184816284043284056771893402444,323717222155306524097842079567772929039988412173455756734208754423352537740389090651056335021074067188357248840197346178056505899228437327,323717188876499659274468927625585554816794444912521366778108788265604340115616246297205722761686206771918242317685341568009979252527176531,1631361387635002802742304345586505555779840617553238869,323717222155304706032508967158366387614683955808641668113608322263091873933036099437522813217622055952864406840840607441485492138346126168,5517609587111557735011486247663463270494164047071669918554,21724293547512423024075463740446041916351480736679321083303192073700487160908038956543480100473686181962435640435596862852862101940091304997395367,2480176842880688491433218724079969282745594988829608,8207183557138646914501286825,1392042666323060026081629282433579669409983251289909004450044225764090589708983028081970982034815933277221525506511421640214128466858,2472506591164683164654126553410762443638145026202539,38640094783359383319061845263982954216523517627816907447078934796634645568677858617566479667157393031534479860279029484877868733406124,3010979238090566973903397581733790868413357,3049090863185712081811295537766148908096430,8262797686615782008771681199,4716808445224209114040808759540274630458572306828973945369596553896959401874134836820544286011621748265557047079995201798572972976,39516258406618696798645042908775010272793985664857735837529179903875636557160253911804670646116559562271311396543793537164597331598257,302790409751547023477503668525716193303127497650,4511928703649079937957763043447971879859,37212286064125713933346909993214386425142196,36957510937897458979606627454056651093547957,169927331187402088492354320591496569371480760821908184354951648401384018940417011163615432062278118589291544208571313500014615478,323717188881915029770798644148199645020198905270795657940952180013984183046504178539013585306686156783840389931156808776918970603755641785,23238612482852622938003934053403255117115988923,2967432401262328458466435182585465026747325,323753438766849312116204778600648868587376439655258870291084547392126441144168169706633202507670626800763311254809038998298815928566127554,29856964829951874786206165037915075,297767842768954025997260547760104414157,35537218121318102842192637165018062,1457892736098062131409433802197305505781162467803568808546150862492247750062659757013998483713898632652631020422266380057388541508599930376578444162079703,177966177937308302713336223873404109291761617383052949607715360460665670202698843961664674312580762107815920978332486754585228400967070589441596824541,323717222155306523956622826734507840888229565014534785880940151394299972792045660321901902834417345781385305191048878214178000767719414754,1457894634121177745765289692131246741686930477393514227379594474188329429768328515583740268652131415595651993208987436974004546266872190168807361619270631,40242836246231619887554211526122473,2221512846935236456656227658968276119854058,2652190216109199529170639756064162820663938954670265382857463226901129642615874526095684384867380311949774600459952269522668117023487449734136,3054524081157664078056667197062924772613116,40891863462119040783928672781081598,297767842154857184562405401256725060607]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 433412161065962404280885112386836058539781034109032351820461148153461733534918899033383627916583069630073250799239331144801753650365340884630541895272208570878314825496987652675200541910603764393713288859785396967323944631755840894911894802123923695688268394297820370931560412359756741165931460288855288337856788391737937587965710910679934498294728504757956899296013930386462037419401332124801241024206373606791947478415146729800682346157036601460087655648366034803359965788287739488883073210555934712399528028151294367539263090464391777894656801159328066875095091024490361379308882496712583222155706037542883137128179514097765744304323953589395635260902661318816234110098051084776215230744751030330460258012306719587326153591020847867541973182055877086036154637575837691224680487323281212222715081917491718301973700951324279328466357118981103541972341135116835511480841865189202317671962475870253511781224978233662496728317504547231464591249238355611173302826803151527641142085203292074058047190790817633216758602087893297724596981601705094236519061724626889861518997518613502313893294530069186557257593855447004492547291980765741921672560784158992028415859325447172308534835186236173802755492375440133125090748399319872024386098900062839053311907234794749929747488450318894962883202197386339698312046758258068050960617360090754953541283709103221709202460362313327908901866869961769554966632649090872987462336474700770631331637194053194510334743329598524157371687098529306409915895015224090778502357255227132034555444720050779283269760408497895609278756136320547184762480537486386532080184760257693451254194675075623643780315046735920076150276359242101015764782714919958382878592075479385431195600177882938311264477299975728864083758407880011262963278639391891698355794280908501165001948938659992394194827884756271259639719233344888213353813031894111386480465836185979759397462770522723192259189506243571841049327727591819001201748806186976792052122770810721306705970606322626365361843557487211279585402716425932926355030474053141836281298010229899066148336153550960358263056625784100132470596823634656106598630554036173171189182220512224018684855908594949292806369761605286476477207977391866747353843501693792953262187137066027299935276220892475791886277666490205869985350931821827124094333317521388601406256506647687167038701207222104843895770738249298327356210696508095143705015515280488437404959208191637782232252979525683533414901445815390982624177394030427916054501516018479359244643741752690783701960077883428213721745877353978903908327053703818751006157406231335704814070551817351043007814273147457309641510697059628292944808359276485027794518650350874563555416960564079973449127182197266021824407317759094969766513283983498584920265925380000838529853571564511436381716756315696335549350310595880854068391452977465839220225156810405729603734371369204858020352294543423353905562427881388497481236919852283514142370923725218604493220030004080637862798026464745164172861567232619712692938634106288195885466022265516712838868822284232357991667029529390)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [196734181878692968323995854476166863872,39516441177356347852893227093703290077940740240469074986936273658225013325487184330133802595979723691984953524870486978795459116637472,177985335230169812059285191098809211061787319360933464316822033407063227491596939493349343513509941959623328951722152395135244481690480356165962276144,39516259085523408766175154194920200602961193267428724377888734386006462218765553540755726972660572809771450546785587413961274059496922,38682546493770835534837883318141604878261724,801578094547363522360396558395135108789278695249319104820874856402928160123119741953177381023124780848458561984413467303992033259818881053607514312790497098664615423]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 12896997327407603845688762070270549399525189872132342950208081615763602727849096420965846292632328989459213062617110405323812094385756476090024887705325061659722806987556364164036214629594264748687445202004047277636691225763296075682238039813273320056537041885294382523833802563446520221018156024013692858276106742478486398041299996970324793443789418179710461769332292297196483901771522184354622298518148884009572203246293533029689541089266219513685021158628919246358481850371537677397339653727418707480236766395458325523403287159626347660535150133715127698812687216155267831010519550679648484326286111302815711182244628599005665045939492121597353260010673387405561945011001766353365899642937606096163887405251922711917102314739101197694304019803304849372685288823488370468730493909696250750881338707657275409372632192599626358500759749106628730685294111320416782551885731048729295214597575493112220183533846940437235297422165998463128458721465004768996350057468188201659314187729215294601258060938744608660362917114081900926833807644519752765725549227167397794849987754938168911366423032406901229661032772979876269032473799099322435910639230656299850048700871323754792933675986929708450204993296708553834839318422523792240333376363408706498691059696840669439710731701937493151763308791188146046721178173567830041310095277558256509925824938157541734422129498460221900610024066972280880514932530162455028625023071252964824855772330788645780442091020713093847957905290598820679623468837798273606191936818169369964910106202265528318127108856558189550460383458713694385807644175372532076163436047967588819561389637671778184557129634041275282592237407544685751888687307992595065177808656132545401427909160849318221238156902401384792743042838958067786413912904710402173912481415702845585479403028735507260237365633490119309046213186138457634857285709178923807916210412708076049989000118160699638317599995029643174693380247571987590427551566719327594417648441500655012770653285026312758196585871155696207495126858851650514166021385741341919564312307184488114363291932929139773763319408816405115128410046955617014229898877034053262686311988769338919586219344746657295409754194451767214069066857043543474560496654436567431525348609461167529594730140424826881887566131467587354382872782937647258993351398039419473556436106852613459208658369115048721501495499513845332501111828099429225103400901660070189919179161536933668653010349346203568875820653043818947230937516030450886475965119454774522924719437453540027975521370714440805787823529286982184046070325527199891947494271753436901899121171361390106231462365033396569508858687783878857597397173579966922711181062650682043732952024949404352386832335551835494078195547514743838611842936325978770171957983562456250312443684279758044282061344603257240837039082466)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4823762012526696385651399520246944147939253854259732918854783125244795698550567081802943912119648064306366362918759073277420871187,32454242386272700473289183571713731,4823762012738549894612334673285150993272871013575033836943677299204511209143571770364278380857542079105341226401765538682598694692,4823786884999636368474701199133646029080154852703531607784270347156417697995927750899174911351151029876685232233257470483010527118,53793017274100392144314679422739541902360111435796683931053343544815749665055797937779508386913989276003993889666872089127821403476668757994072800523015832642720300825419775]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 399031645998818201334784133354174913376160170209847889913293073642254848440609677464427007057935275209593074285888005345380489481772349555523743407083880491962012187970772374533486945090853009980893072886403999843976553415745081415774803532257241653982817471200673167289733280003457322797023490791024734935125540302536462328871304194545227285399921656711507504527816798025642042722425309984334099064256717395196765725797354104489320142182599036955117838548856039185761486632451341539257240528437418319171965025540895096880369597445949939763911871905658151446012120030549031946283264860463122974971029717786280853136203817814092055191776072109522180553336556644688905142727339347991284158583526061494231601612623537149020137259577566983751247483475087550605787442248267004161847667636059565798574641879281141419741512531490421060446879136729526177176198196321040702688092937766747102904526737039603267342029245310936047186999943992413800217857331652270871942185638452770341082210798462672252853036748372325465555370845576916332835486510855153501277737139988078437102202491790534219670342051014563246745703866492529025206140387825891126600226779701993776241739411974435512859665745483020655311352232580053409434513619256401158600951326382825133217268232009682656475781896592991774832765891838149235003905571642973304042308421112750758396520423190040871683095149137124649554996901944040539778585984547188490159187525995740211457317615786382462395065473765195670586339940435307798467246037756312213346854034822336996167706417042849378678033033740407317377947252510826485556474634922587626156180260527690156901527253759955180359506899467595431866474858226907395722338968483518083506842432707533958876485286877188458894300530601818210875379902775591741254059575460356737940141686954597892539973256211153962680838160146915807498820103609361536438488240229304264426445510904287852645223049090677188127804562267819368826745590410887605149240650438074410420021535566466996668834748716773768340765891677571826830339094202721575563874437255193241085183210420712926458904736276598597005428200642406609573063195515442517611888679686671090322056405583870551219190034358572709488662728831949342570888583528348410315522973446239110262497711409856469547315490807052822382531755830660405659454080821515842407964840654675893992167229070572773393572563784973248352910923483088249847826681576441008699936363538372163580075626520472436757013392483471297668999053775872590808342849348268389066502018926563546574069086648460172859086469397158260757808978465987113995808338721189818159852586410449196052620935856533206128363664299606064025982672159080751714169490028154085943949760044512361157310487046242035610147974670078459957470244895392561696136432119325704289728171085954887707202414977959840976100)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [588838136294762742389086855498894549308990949006306006872416615508796564522627788901287465176879212299323976054987320941715471,306308804757870416542864289748878504270343955282257185496597814941792695729145160617451016712064912416626527851490371014181737660168642578,2510022013817169527937209096807706318273016675092191519208172810170132856424363810958463644503273985918850930666780239778954727656663260700694,313496019321508057872448778099774581255850823636130247718243724088006443057409520242239023656023856643142166971068690649728640268353249312,38268557044347194127878337763307781000263035059716548026006090532832286313431904784079123096739438328069429438010201406252786196258858,313496035959558473909391354319343013381587870183552334376454877546140548196704811169254950477566380048173510444110040398128197129742688307,2568159662857417130461372093940390110198837111847889925392234049277400688358906673416154028691042781952798029917618915011150746932075500249141,61956114658142119163457382370903975180110456426310413240167941557069422653,329669314529127011824483075406943395903,38268557045999834049853959260687569270344962659287559859401300548335428520793390896583486328500465685651252275778705624050015104245829,21038456249201817301197158428922214052384490399114661157967201992060312512885240842996200272637376145372758125982855476235019221978778994852601942,319628721052337201043113373324270406900224308203782278198097883727704332546190778140012103903317866308314821754790190340066701964677849254,175737536039144139004113026945538028564668634008183415951243122833511358184340805312839720973276768650191867046432539637760933786425548435773385187547,300704239262265519685221469425471434302288928990,2508988903369970465810808861651590590337679333241590094159626467119600615062910945810579583200312282981957711650728160449113081821339270095087,334986145461851587815856669872042451185,2439314162932590055935668003166453462212852,36150237397956027559116848089225306656822151055351494433750968035610253048133700164642992017499464442384091427043390063618760250597625,36348613544293942338454814940209402,2439312173633945272344174482106995913531644,69691372300930018442830211555581,11403657885233613606169590641555368026068774390265493473577518232739265339573528055324015972973107083897807603551417342182110570337116414,8589247504806682855256203519,11449101955737502082500259348093683155330846154260576447976287039688200708947236080600776751029144036149967962503502551171025321020465409,69691375925493147428529279967491,38313243082525698025324901408893797280096516,38313243082525698008399644209923057177960709,38313243082525767351176027209803820805759238,1392033864445296095100570564864666975309550401783460111819985996885903633813700577277800172027350287463794507619111271039392729374983,11539962343646340625517695657662024825046103823342114158011441175077970893169786214164680836757124220853217174451889535620730117607760136,11676239052341430263361927486418822500443974702500891758507237404387105058496828716422373619109349282694935802039715784486212136975048969,95651750322326334370319665564048203189683746806814195471437663834402720056254794751955034049963707660663143103600105101267839427732941414666,93417811292449749062150836488725721501142777792235883256877697547758551559068325223717864655834631633931678364565922690123386134035232301324,570911791224741243513593725497483534,1392039281716499812620024609715158728746641240588566125759347947796098719132754312325889847085362064512330682176013705047699928228115,1785870989814090243561679597899646721171732,24309206231140994810990037004170356694546489622,313496019306613392336671806977921749419967236721479176778149581139616784933793049495741619475856172022492751863603711174210061151707963680,114582483553630413279186609207371627299033616412281437698021428804406085067262801178319011547714957342855848943463614536071592729586750589842275451380024,2749631080396503214793483566998786656706912,4473793694362807396407014160498420571291211121505777578938434178060904772459304129526140181754463028778494966005789488781866410436,36348613544293647046386061483712991,169927331187377458781316799780927994776245057786569456359325827756240522185468419091086919666990827232827584954394657314475975160,22896811864071554264673017172544282081001212474949509686533743337978677422463601815451768261557986849876952440345243406933262101538513407]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 694697593027987026630640643639903157542328771179806743258489878309570239761316928291176591218162077413719209496746020218865948793512365740095719355075809467139161753189649396761036157782876219999641647203944055881486320101581060942066695865556662360623568247454414286436419686066927762328108541618446434634079832462188121271588499054076777368241637996405316308395609369697121468904078542479211940692479489499609100410170340067177215713905671651160327373678835301282509316933847556481766779285433217258946254189670645056016409872755651028014139654999102252317911336437300649681149675967285993336132517448779091867563208926583510655606403798141447215747208178321866800257138586900543503063980546023023591777471830821025208619474473547590984647998240058562353808468344004107758801474119511709527666770494306941729491946034622752223452983251977143537221069086209318490553564749076765786522049827818454772886653176350221470811711893703936824286178127850934128067992506151185948917346858410561683932571960019169039115391039887973246968339356048374591352579592355596561595403589466115671863456392150242392378817484764128108099591392540729094415587504939164420251445471447987851028664096805383971826545954608333208499894768649961414904821411150005587568518040389705688442056220928966444020393541330731916134602369595585113598226449976326070952559382999215224339127276505694604812302532824385384404593483449403134297243790007754408373759302742112257774082889200874233868077370010704659693774060086834596004743799089268909375593258884464064278985545083860386241637772197504493214787258367453572375116301363219550612455814131564047896161916466893988386411171215810457536585848132144350581164513077229231843481025327209836448503335492788717372902961415812541236841214941952930188322463029385555291002138667993074289160879817639487307449640764192397342639465500625028558451737486592607813861482103733054078296328069225844368505496857676593425463469418556046789456501672070582348903601165884530345745425546183863018823209198937033143440510822406204533335462201388998892459444437094336745616358637092230471199269099377697838913726663005584904320188910311873111524115613474804234815908930414543842969530429202019889532274998680442925404370985352934904667640408046290376744229872982058598963048264208547445706762211788224021990604758167525341585913868021743316676948953847734823863706173820649202645570441270001585516486908174122876364953903245847113069967397974289562529919137019435488925044823301801414554521369121988755940737615404016396339325557213818417745729883448340340661640339303892111695655106493966336883499397403449190673814120098415861801156164930255718554256833881367380019392256020388868961043977190015249179772379880165178632957167288429227827730868692626832944556672204337825336705031490506640041364242953110715098840988489816086109734625061015637396584449738421576282422153896428561402498491091790038197232251862249888051453823567194374848572184795069899499435013063620)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [20743082420334162448891210910757811862334601780570808136436781111749195783684538056478155278831599379118045849008748250636814,4671454717327538345688273652747531860383671271938055178955711129833392852612987540816089068441790634251445443070270221618927215121,297767599320549958674641280493946937875,271180036964455537027206124799605350942,24544234936186782108758150679420370435469001510921451060558287642681920978531516321260325415277252271298927690126756709245471,27518986795742900804041769565567840114696822584260716547339207221416747039094917377473676862255971053113088144239361821614625,28180042764533149402993684873600611154525227267224997766623856016691152830331228723298866072695686337960679356264385179918882,30493738655299019499325388451715309793924643657599982034120126800151573099658318433687028309234689834927248598351966933983779,220668398816234923693638457689477653028,36722161153980882559390521996180000107242021,13786406885094003910304465014603318179499704372424020318271129857723316849018633266944232232261573913565608531822106655289762788694420495536327074346,38268559077094540272142499306560426438182113059515665817438339433738197151445310651660795502455849091640775006804402081344903148839474,4671454717398146740792212559495935900243128627876758071728385210262356194393395874230612069857444999380199211898595698977557029427,38645640124400264870756623589731028654012318101538670913624485771299017018654955981316922847730628668272497480469456509818755589710399,560908521613374739083368433734509972876240851151065125357640203908452919842893634540173221035801241514513247346930084053361386,310497809568894427184092389624804920165077715081013504377446483899691726683345260682380900617532082692502546465727052866507991022416536302,38645640123739208901966374990779113345979547061710266171374654862508476166512205865632402681031207309024813407419582285742209855759088,316585083884869721500456081949016376746306161327475616289063916924631034812814808343094437265824490892300026001950340575175292238839259891,39017177862751398093149882491454286562240029629810625540572643147993179871998358415227576533184208882282891140011412728822210314216180,564544329441721106377603967928690213595297076907368672063705772282462151694693346942211761693219675581174999013067712524034805,50423664686732885939457368752599036137698493070116776888247044,36144692058567785929397691260857020489415278181200742800600627076449023805518088913396912068687256163146737285974511168735682320507761,11403541420921876975732495867045393973970257641085819130420905002712834537483573542903221748773808500817830957952842406524312303561712519,6420934890263915112056201258005044011335257049333827342282547403968907426036142918542795314989565382947294577299871430500040313749988229495900180052610706863250775057407]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 37345207575927074490676070015465033734559025358269693048274633578621378871761739360156187866769505228364611504133497140583687639423827032045522267781217233655345711223378807874019088728920690158496727018515743075581800740840096498891229580403103708258888977909323932528597068401483415501639422944835456364765984337615264651034669932682785600879918489802633946138553482611092974711290037722251657891152723104799197599650521409775226381580382601723490506247470772623332138404064069079852412024970963004896954059155080977277977925129350659816189704948680357456780811193071117751080503305881917270278860064679993362178552700570345196928467355547883219681923222861041274898400180171908408440638851860370607586700714946125344567371771390522160847585270444005738795884739371731183672674014770785467424191283981800214583514864302515881994843853150436010273239284416381770686294834227056958093510446043744002019334766325258434666200250671127414519970430532518101450399953760455888962241592098364258194266531345334267039353711583941317071848250271048466705745654407693478502430996227061942456650866056348660160729506614464987922714574118137027486197319851207021138119221002244187894766902918462158707403214810906652183383593518938239536627298372318254983222668833355665470256617224400264462218524470672719019925420447755273360464192120687255318421218849460978768007120636807521363694032785383064934934529040096925060746715644417463800968982170748789517314434519166728087982199100501307861329917179576445111350289743555897336611922128379395225860780923145863725373942757034362135852037074814781439122907100636699425447978330104922566454584202714959376748481180797753174249756059885928138697442101704900240961225100981432659735226305903890965628002704237939398336504957784373248631649870127559864692614793171301093629109928713682803453730282487870047002731098630278057009933180850209022425758344451847624388895616699537446627899488898875248588091680398437975781744486983707961964180808986259906156432262869739072881789685409576166261787321369577135177280753815848806629649760112716044472706308679262493624322077962981647652324549097081276988508637343792193467615157801163177743400670242022572671615320005211567459038243095625935290849023085265246246110681794916285479236646402833431695105772816104169742056013309560126770878452666779941418038297455818706560180200297630443398890875141916151151679538780839996004248121667636021471608609166641589469644650392643554796774839864379607601871888014036550197790818370085886085532310654133889836275137862587417569224821209441717505940164269649668836882733811527378649526300186997045163319825681365803371849928941366577867568813367585838304161162252454219220226253867840302247611685473842717687884043826725787728199324877095856190551688021801262272918143478205765151536514344079467527832687924618892906632004764679441836398325271815321165749837384266243487587601515491129250065450017)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [298430914521246618345520159337830720555,4671454717327538345688273652747531860383671271938055178955711129833392852612987540816089068441790634251445443070270221618927215660,765278710107748344317139652515641110537372837132071052340066232616785874357219845518584158854994632382215254791746345043409538959248504184218674,4564356874791836985094294809316214604137957070234150742373600907329667103337543740391689284241156950733228362205362606691141657653,39022723202800695691659287918774488037679673543789781967847670994262605516516521066050359366960791650893742685160207395587496075174966,37897019305252140936658314042520706569975466453521601984422014250024065346147023223078512629330178972112413794112940384952114709898298,20742921001393132898671564421083806429000957041004535127540448426922504537968053059313232143885575445148866087078693041185852,25122755447071956480513276726233577254272977903021593659550540001389219036890559430182341316919253647255522165443210318228836416405742656,24759352733128636709309190388890551651002605265217682367602138116166577960115728830464098715961202636947158839424099568939276909127246916,4565710882679911611787098069845892727420285600126032331381000689224587904999443515105775728041440097565417440905392860784788350024,38141014238334853344535155481168034584886878022793698371978009775255476853690160693986478952442308251939312426003610897931196461851721,11403541417535369758563334532315151550432467971845437013443446865603682881313391726423104095699691111877375070635081722768044929264493647,169926008843412544705917455737518542266375839047866302769892784587385019224097688478872603707817517246207148891776402520740570193,37901382742012958516056544771871448195511624793242255764468146568976791408656087332083766009893692861014505752382010445010123477853266,11676239042862631036065095752427857570091279500260928395361377310805159937668473724019369207399621127365152259820491183611775430456091732,2568159390231886632518237739308351491260001397875169771662587834160733795115807048062180226694046629367452163870678616325839074763173221475413,1392033864445235566230875797401751898246150873480120752290961691339858077684675522545184436544504569316837365108673963394739353003095,306399171608541202140767669423968095654406355639417834110415771212284087466809161567757135557908658533755878025838025079394787585920443480,37402181705077668505138148571147977442954763188468219764700800420115093051305070398903603125659389130176872542087188351496625726792794,1392042666323261785285670614001713619618536039793885846663720496285799027318743637182980738861039511634275484182203785754045619217519,11403541417535369758563334532315151550432467992216294342880578313824915140474751926348639187335651948068530605901542210260640379130979440,1392033864445235566230875797401751898246150877956090618027414344962810434817309685906323412457221318005524302536645071880312351466662,271182714410914497495021633079165592768,546034762315594145606950339303772624480101745784368797923735606014778789540076629259106463800907647605442445076367058491516216,1631450905145583460466335747792143413221140150303040826,1392033864445235566230875797401751898246159031073167582021254181065342171324873758471298641942844730884481448281690831842269905134907,553306377972286880195421407692133105918214197296975891335866742762797253243676054063183545115744515738765948408642315432863036,3072287947094706276957588833492994317062979445894357828270690087697776865523624222683276639527013877589156764641861545978453670602068,4671455213351513950859093560285911873071596741325876906991126143300868859981529777840174013413705663746671462056748665993372476789,21038474484222598351119756647639178402294022712337597416651034104989796419255568395081603532770690075266388147812623994999628808090215805314246086,4671454717458668222309874479565996505836949218681360551247820136344324773062317302871631785356577312347702442322874679570668299725,4671454717317423108452878233276193700362789415304688415375653831816838362342098458225834781608973661826154924110011227998792033747,93417811292449749062150836488725721501144145157723516136466427440814698466873963876566840527368378890483830595435254718263040566645747721684,234585592862565353710202005058267793816690510257278397206923852182346474711015549457744962778147066207194103948530321872230917606938888150473285611838155944677506203716238994890569048761854,4671454717317423108452878233276193700362789415304688417185236766115435965326018746703045665036808142315862281697903876997508081151]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 25279556748249081355493230972850380050640184310465846509459592590214757705644715625835645810500754941850832140801619493288589608456511957798371076401286845810122363064917553180624278150868652414279320514710405810660341111025921400906289679766500553070727737577153876520093222174621862090921258663487026948448894550679538327328816248857805904097178532649090903685225644920449792924682665468614744068126258499333701914964839291130857309155607004061757145316335229601456258176931745832704155071365657047790841218180776368249261011027407233457677837031850753636253609559800854406661330406553596723310381785290062380517736369018479366341066423251847837627708797524817332667196546032368841746559956262279186112406757266598539615778420240994560519690167863269509183845373156530298758630916555297654762294526335275625050580658672653289362193963213741432018009209117918764749756454020580019928101313218068940755384931094580871728881366612983729931020724630987071966998959138248854593928407781400870484434774674831384551119994813267835176608353086644285779616516535054272680307839645366336436024908324565029009103859982080458984765651719981259436125416844646152238700139304624532271023645491156167396485048346077898959841923653572932088658479790529944345903460258664117555644063097733877564535848227031406650008764759447939528903350983838406890725988898387091634905820393117158604874918972822598869577439177856250994101004549643334826984358845274373055872676872252386859744605880080472814553616848441782579090179369077547309641527375241487206160418445020972259138739812979013618371123402493190407572802706912807377447981878865769171297795662735372596469672020511570001663820645916378643095712115175595368443565739456400011259502241402470764373935642617735112679150704019523632702752467669255977648235401492375300403643945850620045975174564383843878960081967174716429178302107055155260406944286821869079108403626642935867075719595187824128773856537106370940286149349463076196770499398194217184176245226660822001159703644665091866641295571298870909124706093946934226468753396425852209159777885426572771813088164307030751646026611165430257227929584669949782227212992889497955522456153299115047489343876368026012095878745587563741153294709308556307070663829945258627792723007505229264911085454425640368543950821130156054725914513123694160978232448715741395812222758122654228638172592775873015656145051127980104182332843294736574594785113216853065517354531753401136005440105099863336829372717405668550967432669738564695213811988479734414144106100227012008302284886569881617137375653680952553868029767117629076547201336304818132348847491718519553081329542673201404444980586501116976768459778728470765303794568515389268179764065755770724445174549079504400330524805867754035574111178067714521104441357965044694132992052915973639451324321470377658344379059397695199200525020848457579206069056729261735407626636436833555838168114882160218778858164519989452447603599845494310974665860780617780644452191240789687772195046127050173752315443989809995535359617908765920449855415875770069977219621280)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2532094848802872668294868703745581839477655872510794615701118119605978883457607500175977702822321332103943697764532201239]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 280 s11 9728 (Replay.Compact.unpack 280 9728 75804604663648544112828413315061239480797754814079921220223508833884596768187379807546745299015383919463683270393318535909979375268563069927762242973015183825222291741059130184528771039384305229453841713801583144243299627602904232397786574294631422787537560937276594685754703396848677284548186495092694296625012865260153700217527765946242249406682234443710123273777390453708027914784195853525001254043270502868450292311084587409913618778824431299970825677370010724277727883170070949420944800679382612718158054906331771594230227899713029597501876827524172212362571269341053273450129685686683363565942846033772526009310611647064313817347124526490030333476624602040481233067275063223275123119253853837648904684881734163088403901674604421359323056019972094688925342266190238450664896641868909014141674661907101893212411794052113747436738075607103689868299383268626322861032633712915509790504814930975811756696522558761963107916960805528164733875151050369380016374241284911204319611561024567934754201286428417575531310728811820685978612223005102450788975283967329973219987008027112552854891849129435426379995561070725687533894279073864160186697705941702858188860183141763467420942548510409792293464558081488730534302149158012157365743141595614187984490861510785307095189298884448337906259749671704031980726016825625168112188727885576979951618168209964875867694057910235234385202428072750599618385791946252974000113652626032147133398865268209474984363134021557232507108672412048984380610122515163488386902655153379680294618483726730601690616867418885176445283915565531279513589159929)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203544636947913293462730316795612251494095193580576445032 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))) 10007
  rw [show get s12 10007 = 3618503004345730155203544636947913293462730316795612251494095193580576445032 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203544636947913293462730316795612251494095193580576445032)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b6 : f 6 = false)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = false)
    (b16 : f 16 = false)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b32 : f 32 = false)
    (b38 : f 38 = true)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b87 : f 87 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203544636947913293462730316795612251494095193580576445032 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203544636947913293462730316795612251494095193580576445032 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=12 ∨ z.val=24 ∨ z.val=27 ∨ z.val=30 ∨ z.val=32 ∨ z.val=41 ∨ z.val=45 ∨ z.val=47 ∨ z.val=53 ∨ z.val=58 ∨ z.val=64 ∨ z.val=77 ∨ z.val=96 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=175 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b6,b12,b13,b15,b16,b20,b22,b23,b26,b29,b32,b38,b48,b49,b51,b61,b65,b67,b76,b77,b86,b87,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
    exact eq.mpr (j8.mpr trivial)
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
  have b6 : plus l z d 6 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 6 = true ↔ (∃ i,(z i).2.val=5 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 5 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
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
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b16 : plus l z d 16 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j17.mpr trivial)
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
  have b23 : plus l z d 23 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 23 = true ↔ (∃ i,(z i).2.val=22 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 22 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b26 : plus l z d 26 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 25 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 25 0) (portPin (p:=z) (d:=d) (t:=l) hp 25 0 ins (by decide))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j16.mp (eq.mp a))
  have b38 : plus l z d 38 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 38 = true ↔ (∃ i,(z i).2.val=37 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 37 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
  have b48 : plus l z d 48 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 48 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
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
    exact eq.mpr (j12.mpr trivial)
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
    exact eq.mpr (j13.mpr trivial)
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b6 b12 b13 b15 b16 b20 b22 b23 b26 b29 b32 b38 b48 b49 b51 b61 b65 b67 b76 b77 b86 b87 b90 b102 b113 b125
