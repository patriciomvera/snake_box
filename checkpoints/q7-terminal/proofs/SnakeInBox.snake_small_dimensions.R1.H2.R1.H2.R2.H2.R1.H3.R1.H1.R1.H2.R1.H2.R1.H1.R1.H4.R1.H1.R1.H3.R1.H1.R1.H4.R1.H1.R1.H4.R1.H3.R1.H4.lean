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
namespace Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4588025)) (.fork (leaf 4211067) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (leaf 4489617) (.fork (leaf 101716973625397) (leaf 4243765))) (.fork (leaf 138003676356763) (.fork (leaf 466329117457) (leaf 70926889590849))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 56007327)) (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231)))) (.fork (.fork (leaf 57842559) (.fork (leaf 4506053) (leaf 62129454243881))) (.fork (leaf 52615184480) (.fork (leaf 68727329300533) (leaf 470490374939))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(monoC true 18 8 (by decide))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 28 10 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520)) (.fork (leaf 139104396091565) (.fork (leaf 462973264647) (leaf 140200551768223)))) (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 1188499817268455153417691201632) (leaf 54516201))) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 72018749857795) (leaf 138005018271867))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),⟨(incC true 21 42 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))) (.fork (leaf 4538759) (.fork (leaf 57236277) (leaf 59930162339885)))) (.fork (.fork (leaf 141303956250857) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661))) (.fork (leaf 103915996946589) (.fork (leaf 689) (leaf 70926621122665))))) :=
  ⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 475457037097) (leaf 96211495673895)) (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 4407735)))) (.fork (.fork (leaf 43219853397) (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773))) (.fork (leaf 66528440279127) (.fork (leaf 138005018599635) (leaf 472101184289))))) :=
  ⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),⟨(monoC true 17 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 38118957065) (leaf 120409073868827)) (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 4399639)))) (.fork (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 123709085524113))) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 58384713) (leaf 139105066770555))))) :=
  ⟨⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407763) (leaf 4391291)) (.fork (leaf 124807926014083) (.fork (leaf 85222285795459) (leaf 452503003883)))) (.fork (.fork (leaf 601) (.fork (leaf 109412615250051) (leaf 911196409186092210184163819568))) (.fork (leaf 4506095) (.fork (leaf 467537224469) (leaf 460020114175))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 96211495673899))) (.fork (leaf 4538837) (.fork (leaf 113812943986823) (leaf 455724622579)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 4276597) (leaf 4506097))) (.fork (leaf 470893077275) (.fork (leaf 67626072629275) (leaf 99509627953203))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 26 52 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136903762026649) (leaf 107213323526147)) (.fork (leaf 102815008776219) (.fork (leaf 28039358603267) (leaf 4563499)))) (.fork (.fork (leaf 54696447) (.fork (leaf 4260137) (leaf 58384681))) (.fork (leaf 97318390046765) (.fork (leaf 51809779796) (leaf 56630687899719))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 11 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(endC h 19 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55450203) (leaf 42145980485)) (.fork (leaf 110511187370119) (.fork (leaf 57285435) (leaf 4407727)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 4325659) (leaf 4456857))) (.fork (leaf 56367819) (.fork (leaf 124801751244899) (leaf 54352341))))) :=
  ⟨⟨⟨(monoC true 15 7 (by decide)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 20 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 476933612333) (leaf 70927023808577)) (.fork (leaf 1124119076801887445821395845190) (.fork (leaf 43756789853) (leaf 4407775)))) (.fork (.fork (leaf 53926305) (.fork (leaf 139104664330421) (leaf 4538779))) (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))))) :=
  ⟨⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 4424185) (leaf 139105067229307))) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 4292987) (leaf 4391269)))) (.fork (.fork (leaf 49796268086) (.fork (leaf 4506083) (leaf 4538769))) (.fork (leaf 55220799) (.fork (leaf 1020129090227928585098253926428) (leaf 57056031))))) :=
  ⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 14 4 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 24 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926889525313) (leaf 15940131898786537499)) (.fork (leaf 44964896879) (.fork (leaf 96210421899303) (leaf 66527500754985)))) (.fork (.fork (leaf 55614063) (.fork (leaf 1084509830362486425114991837238) (leaf 31339772813353))) (.fork (leaf 53565813) (.fork (leaf 921101138278652443468940214356) (leaf 88521357598865))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩,⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 16 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 5 2 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (leaf 123709622493337) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096)))) (.fork (.fork (leaf 16480603444543774819) (.fork (leaf 120407060602907) (leaf 56548065))) (.fork (leaf 1104319288916514748262704726078) (.fork (leaf 792339658304644129070137147440) (leaf 54663675))))) :=
  ⟨⟨⟨(monoC true 26 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 123709085573265)) (.fork (leaf 72022507954179) (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454)))) (.fork (.fork (leaf 623) (.fork (leaf 4358513) (leaf 141304224751841))) (.fork (leaf 4227457) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023349823) (.fork (leaf 113811198697607) (leaf 58203051))) (.fork (leaf 141304358985951) (.fork (leaf 457201197817) (leaf 4522423)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 69826975162455) (leaf 136905641205941))) (.fork (leaf 57662313) (.fork (leaf 4530727) (leaf 140203907735727))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 27 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440475) (leaf 464852542219)) (.fork (leaf 64328477483107) (.fork (leaf 48051224604) (leaf 137997233119323)))) (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 58384725) (leaf 140204578660475))) (.fork (leaf 70926889607261) (.fork (leaf 50601672770) (leaf 99516339658901))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 139103322218653)) (.fork (leaf 57105189) (.fork (leaf 141304358969569) (leaf 35737416622125)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (leaf 138001260109979) (.fork (leaf 45636067449) (leaf 113809185431687))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 443643552467) (leaf 58022805)) (.fork (leaf 4235779) (.fork (leaf 127007083520135) (leaf 53823291506)))) (.fork (.fork (leaf 641) (.fork (leaf 4588017) (leaf 88521223381137))) (.fork (leaf 57613155) (.fork (leaf 22541129293829) (leaf 132503030833297))))) :=
  ⟨⟨⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 29 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 27 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904298930329) (.fork (leaf 4456905) (leaf 16228415060087103611))) (.fork (leaf 464449839883) (.fork (leaf 4325697) (leaf 129207986053219)))) (.fork (.fork (leaf 137997098901619) (.fork (leaf 58384693) (leaf 52212482138))) (.fork (leaf 631) (.fork (leaf 437334549187) (leaf 68727597867061))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨(incC true 22 44 6 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),⟨(endC h 25 true (by decide)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 4407711)) (.fork (leaf 4506031) (.fork (leaf 123709622509721) (leaf 76425118900227)))) (.fork (.fork (leaf 16516663028424859803) (.fork (leaf 4538777) (leaf 105015642808479))) (.fork (leaf 124801482776611) (.fork (leaf 100617059360903) (leaf 58399683))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 11545476112387) (leaf 655)) (.fork (leaf 53959077) (.fork (leaf 473577759523) (leaf 583)))) (.fork (.fork (leaf 101716972740661) (.fork (leaf 83022322917507) (leaf 56908557))) (.fork (leaf 55073325) (.fork (leaf 935920755438411884356153589818) (leaf 4497955))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩,⟨(monoC true 13 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384761) (leaf 140204713140347)) (.fork (leaf 4506001) (.fork (leaf 101716973494325) (leaf 138003407855771)))) (.fork (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4432411) (leaf 16079778123998781467))) (.fork (leaf 665) (.fork (leaf 35738356211759) (leaf 4440461))))) :=
  ⟨⟨⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017))) (.fork (leaf 52883652708) (.fork (leaf 100615985488007) (leaf 455456154355)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 68727329169461) (leaf 4342093))) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 57449295) (leaf 4243763))))) :=
  ⟨⟨⟨(incC true 28 56 10 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 91] (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),⟨(monoC true 26 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826572574767) (leaf 56531679)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 54532587) (leaf 114912858284177)))) (.fork (.fork (leaf 72019286728707) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (leaf 55401045) (.fork (leaf 615) (leaf 767577834835439090877182820374))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 15 4 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4309361) (leaf 822053845287203943693542785036)) (.fork (leaf 35737416605737) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))) (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (leaf 96217938911367) (.fork (leaf 54303183) (leaf 58186665))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel)),⟨(monoC true 9 3 (by decide)),(monoC true 30 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 4456887) (.fork (leaf 645) (leaf 29140078370853)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (leaf 40134925950981) (.fork (leaf 68725718556749) (leaf 569))))) :=
  ⟨⟨⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99509627953173) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (leaf 464718308107) (.fork (leaf 129208120270947) (leaf 54876693)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 137997233119347) (leaf 58384717))) (.fork (leaf 140204578857083) (.fork (leaf 70926889607285) (leaf 55253571))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 22 44 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 911196408632676376074215096368)) (.fork (leaf 57088803) (.fork (leaf 67627146567723) (leaf 56171187)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 45501833335) (leaf 87420906365063))) (.fork (leaf 443509318355) (.fork (leaf 58006419) (leaf 4440573))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 8 16 4 (by decide +kernel)),⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 123705863954577) (leaf 4325661))) (.fork (leaf 16480616639220310139) (.fork (leaf 120407194820635) (leaf 4407743)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 4260161) (leaf 4588001))) (.fork (leaf 4276521) (.fork (leaf 4391289) (leaf 58384685))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 130304007577645) (leaf 4358525)) (.fork (leaf 51944013910) (.fork (leaf 87421443301511) (leaf 629)))) (.fork (.fork (leaf 4210999) (.fork (leaf 67627683438675) (leaf 4342043))) (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 4473241))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124802288115811) (.fork (leaf 1188499817268446144018875940960) (leaf 4407799))) (.fork (leaf 58383297) (.fork (leaf 136905372803301) (leaf 55958169)))) (.fork (.fork (leaf 653) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (leaf 134705544077493) (.fork (leaf 99513654485013) (leaf 4596271))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 31 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 129207851311203) (.fork (leaf 990414901474535384244131266576) (leaf 55056939)))) (.fork (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 841863303177095435342177665044))) (.fork (leaf 139105067163771) (.fork (leaf 4596271) (leaf 4571537))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452368769771) (leaf 91819355463811)) (.fork (leaf 67627280851043) (.fork (leaf 15935627749403353115) (leaf 119309428007063)))) (.fork (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 671))) (.fork (leaf 69823350956087) (.fork (leaf 473980461859) (leaf 4440493))))) :=
  ⟨⟨⟨(incC true 14 28 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 19 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57731273269289) (leaf 455590388467)) (.fork (leaf 123710025162911) (.fork (leaf 53582199) (leaf 4227445)))) (.fork (.fork (leaf 470758843163) (.fork (leaf 16476099295160590435) (leaf 125909315919971))) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel)),⟨(monoC true 5 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 26 52 9 (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 58384669) (leaf 4407803))) (.fork (leaf 4309293) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)))) (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (leaf 110510650499207) (.fork (leaf 435857973953) (leaf 4391281))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),⟨(endC h 13 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel)),⟨(incC true 3 7 2 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 122606218076311) (leaf 57269049)) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 35737416605713) (leaf 4260225)))) (.fork (.fork (leaf 4243739) (.fork (leaf 812149115899509319876720771140) (leaf 56351433))) (.fork (leaf 54335955) (.fork (leaf 476799378221) (leaf 70927023808625))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩,⟨(monoC true 9 5 (by decide)),⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55827081) (leaf 4555191)) (.fork (leaf 43488321625) (.fork (leaf 85221614641283) (leaf 136905641074869)))) (.fork (.fork (leaf 123705863905425) (.fork (leaf 472369652513) (leaf 68725718491165))) (.fork (leaf 38655893521) (.fork (leaf 132507191861423) (leaf 48185458718))))) :=
  ⟨⟨⟨(monoC true 17 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel)),⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 55024167)) (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 68727732084845)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 452771472107) (leaf 4424117))) (.fork (leaf 4473223) (.fork (leaf 53002939) (leaf 467805692693))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),⟨(incC true 14 28 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel)),⟨(incC true 2 4 1 (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 62129722466349) (leaf 15935667331822084195))) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 138001260044443)))) (.fork (.fork (leaf 681) (.fork (leaf 475322802985) (leaf 4235779))) (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 66524279119913))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(incC true 19 38 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 29 59 10 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨(monoC true 17 5 (by decide)),⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53746059) (leaf 138005152948451)) (.fork (leaf 136903761928345) (.fork (leaf 4473289) (leaf 16223910910703919227)))) (.fork (.fork (leaf 56711925) (.fork (leaf 47245819920) (leaf 4358465))) (.fork (leaf 133606032564323) (.fork (leaf 4374825) (leaf 137997098901611))))) :=
  ⟨⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 22 7 (by decide)),⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528037642343) (leaf 100615582834823)) (.fork (leaf 42414448713) (.fork (leaf 66528306044981) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 80823165411331) (leaf 16512158879041675419))) (.fork (leaf 138004481728683) (.fork (leaf 4571545) (leaf 56498907))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 54483429) (leaf 478410187567)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 135804653068439) (leaf 70926889590897))) (.fork (leaf 4407751) (.fork (leaf 136904835899593) (leaf 55990941))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 3 (by decide)),(incC true 31 62 11 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 442032743119) (leaf 57826173))) (.fork (leaf 134702322065461) (.fork (leaf 466194883345) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (leaf 4522489) (.fork (leaf 58384765) (leaf 64328208916533))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),⟨(incC true 7 14 4 (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),⟨(incC true 23 47 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(endC h 61 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)) (.fork (leaf 97318524526737) (.fork (leaf 4276531) (leaf 62129856700463)))) (.fork (.fork (leaf 139104127590573) (.fork (leaf 102814874558491) (leaf 463107498759))) (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 4243757))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55417431) (.fork (leaf 4555189) (leaf 41743278143))) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 1178595087880760525202285363292) (leaf 84122371432583)))) (.fork (.fork (leaf 53188935) (.fork (leaf 4334095) (leaf 57252663))) (.fork (leaf 141304224751857) (.fork (leaf 950815326183454880137596502112) (leaf 120406925860891))))) :=
  ⟨⟨⟨(monoC true 15 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 3 1 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)) (.fork (leaf 56335047) (.fork (leaf 124801751228515) (leaf 54319569)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (leaf 476665144109) (.fork (leaf 54628696190) (leaf 55810695))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 30 61 9 (by decide +kernel)),⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 440556167885) (.fork (leaf 29140078338053) (leaf 66528440148023))) (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 51132995575837)))) (.fork (.fork (leaf 99513654517813) (.fork (leaf 133606166782051) (leaf 54893079))) (.fork (leaf 132506252353681) (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432))))) :=
  ⟨⟨⟨(incC true 6 13 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),⟨(incC true 27 55 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578791547) (leaf 70926889607277)) (.fork (leaf 124808731320451) (.fork (leaf 128108474425541) (leaf 116008879808643)))) (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 4407687))) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 467671458581) (leaf 26941189365801))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 14 28 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 460154348287) (leaf 138001528610971)) (.fork (leaf 679) (.fork (leaf 96216999387271) (leaf 54155709)))) (.fork (.fork (leaf 475188568873) (.fork (leaf 4465183) (leaf 118210990497927))) (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382))))) :=
  ⟨⟨⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩⟩,⟨⟨(incC true 29 59 9 (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),⟨(incC true 16 32 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42951385169) (leaf 66524816023605)) (.fork (leaf 4555249) (.fork (leaf 123709622395033) (leaf 4342045)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 56695539) (leaf 4292929))) (.fork (leaf 127008962797667) (.fork (leaf 54712833) (leaf 4309289))))) :=
  ⟨⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),⟨(monoC true 22 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),⟨(monoC true 11 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233135739) (.fork (leaf 1158785629216065251710269030484) (leaf 42280214599))) (.fork (leaf 4440541) (.fork (leaf 67627683438643) (leaf 1025081454921766890906921844766)))) (.fork (.fork (leaf 141303956250849) (.fork (leaf 4374811) (leaf 16223858129850556443))) (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 124801482776643))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 931005867666333557035696324664)) (.fork (leaf 4456951) (.fork (leaf 478275953455) (leaf 70927023743041)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (leaf 43891023967) (.fork (leaf 95118293082253) (leaf 441898509007))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57809787) (leaf 39058595863)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 466060649233) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (leaf 4473337) (.fork (leaf 58384753) (leaf 841863304062557166928214507588))))) :=
  ⟨⟨⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel)),⟨(incC true 23 47 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),⟨(endC h 55 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067032699) (leaf 124807791796355)) (.fork (leaf 50064736314) (.fork (leaf 85222151577731) (leaf 55237185)))) (.fork (.fork (leaf 40266702889) (.fork (leaf 139103322218709) (leaf 109411541508227))) (.fork (leaf 4440477) (.fork (leaf 57072417) (leaf 131403384938543))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56154801) (.fork (leaf 45099130993) (leaf 443375084243))) (.fork (leaf 62127843434573) (.fork (leaf 57990033) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 1084509830141125496230477217846))) (.fork (leaf 140202833862863) (.fork (leaf 4489713) (leaf 123705863954585))))) :=
  ⟨⟨⟨(monoC true 19 6 (by decide)),⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),⟨(monoC true 29 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67626072694811) (leaf 4374835)) (.fork (leaf 119311307448473) (.fork (leaf 4243741) (leaf 127008827564131)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4227369) (leaf 4440571))) (.fork (leaf 4358445) (.fork (leaf 625) (leaf 1178586625400023222798062420060))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67627817787491) (leaf 822053844696854088489839919116)) (.fork (leaf 141304224686305) (.fork (leaf 4424089) (leaf 461630923525)))) (.fork (.fork (leaf 58219437) (.fork (leaf 457335431929) (leaf 4571575))) (.fork (leaf 649) (.fork (leaf 30239724216359) (leaf 139104664461493))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 30 11 (by decide)),⟨(incC true 17 35 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 577) (leaf 99509359386645)) (.fork (leaf 4563499) (.fork (leaf 4522395) (leaf 56875785)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 133606435217507) (leaf 55040553))) (.fork (leaf 137996964618331) (.fork (leaf 138005018534011) (leaf 125908377215173))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 58] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440501) (.fork (leaf 4505991) (leaf 141304358904033))) (.fork (leaf 62125695688749) (.fork (leaf 86322064891931) (leaf 1010224360840251973481320742936)))) (.fork (.fork (leaf 4366867) (.fork (leaf 46173003905) (leaf 443777786579))) (.fork (leaf 123710025113807) (.fork (leaf 58039191) (leaf 4268551))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel)),⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 643) (leaf 140202699514015)) (.fork (leaf 53762445) (.fork (leaf 54429248413699) (leaf 138005287166179)))) (.fork (.fork (leaf 123705863938201) (.fork (leaf 57629541) (leaf 4506057))) (.fork (leaf 464584073995) (.fork (leaf 29139004465157) (leaf 47380054034))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel)),⟨(monoC true 27 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨(incC true 22 44 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4374849) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (leaf 132506252353737) (.fork (leaf 137997098901595) (leaf 58384705)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 118207768879239) (leaf 633))) (.fork (leaf 437468783299) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨(incC true 4 8 3 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57432909) (leaf 99517815234611)) (.fork (leaf 119311441666201) (.fork (leaf 89619258433539) (leaf 62129856897071)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 87421711769627) (leaf 56515293))) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))))) :=
  ⟨⟨⟨(monoC true 26 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),(monoC true 21 6 (by decide))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127005338427527) (.fork (leaf 7129) (leaf 85218258296859))) (.fork (leaf 33538661785629) (.fork (leaf 980510172086854270676569718796) (leaf 473711993635)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 56924943) (leaf 4456849))) (.fork (leaf 140204577906811) (.fork (leaf 841863304062557166928214392852) (leaf 4555257))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel)),⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 4588025)) (.fork (leaf 4211067) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (leaf 4489617) (.fork (leaf 101716973625397) (leaf 4243765))) (.fork (leaf 138003676356763) (.fork (leaf 466329117457) (leaf 70926889590849))))) (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 56007327)) (.fork (leaf 44562194537) (.fork (leaf 68723570810925) (leaf 442166977231)))) (.fork (.fork (leaf 57842559) (.fork (leaf 4506053) (leaf 62129454243881))) (.fork (leaf 52615184480) (.fork (leaf 68727329300533) (leaf 470490374939)))))) (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520)) (.fork (leaf 139104396091565) (.fork (leaf 462973264647) (leaf 140200551768223)))) (.fork (.fork (leaf 792339658304644127970357018656) (.fork (leaf 1188499817268455153417691201632) (leaf 54516201))) (.fork (leaf 931005867666333557036501762136) (.fork (leaf 72018749857795) (leaf 138005018271867))))) (.fork (.fork (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))) (.fork (leaf 4538759) (.fork (leaf 57236277) (leaf 59930162339885)))) (.fork (.fork (leaf 141303956250857) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661))) (.fork (leaf 103915996946589) (.fork (leaf 689) (leaf 70926621122665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 475457037097) (leaf 96211495673895)) (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 4407735)))) (.fork (.fork (leaf 43219853397) (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773))) (.fork (leaf 66528440279127) (.fork (leaf 138005018599635) (leaf 472101184289))))) (.fork (.fork (.fork (leaf 38118957065) (leaf 120409073868827)) (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 4399639)))) (.fork (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 123709085524113))) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 58384713) (leaf 139105066770555)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4391291)) (.fork (leaf 124807926014083) (.fork (leaf 85222285795459) (leaf 452503003883)))) (.fork (.fork (leaf 601) (.fork (leaf 109412615250051) (leaf 911196409186092210184163819568))) (.fork (leaf 4506095) (.fork (leaf 467537224469) (leaf 460020114175))))) (.fork (.fork (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 96211495673899))) (.fork (leaf 4538837) (.fork (leaf 113812943986823) (leaf 455724622579)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 4276597) (leaf 4506097))) (.fork (leaf 470893077275) (.fork (leaf 67626072629275) (leaf 99509627953203)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136903762026649) (leaf 107213323526147)) (.fork (leaf 102815008776219) (.fork (leaf 28039358603267) (leaf 4563499)))) (.fork (.fork (leaf 54696447) (.fork (leaf 4260137) (leaf 58384681))) (.fork (leaf 97318390046765) (.fork (leaf 51809779796) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 55450203) (leaf 42145980485)) (.fork (leaf 110511187370119) (.fork (leaf 57285435) (leaf 4407727)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 4325659) (leaf 4456857))) (.fork (leaf 56367819) (.fork (leaf 124801751244899) (leaf 54352341)))))) (.fork (.fork (.fork (.fork (leaf 476933612333) (leaf 70927023808577)) (.fork (leaf 1124119076801887445821395845190) (.fork (leaf 43756789853) (leaf 4407775)))) (.fork (.fork (leaf 53926305) (.fork (leaf 139104664330421) (leaf 4538779))) (.fork (leaf 48453926946) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))))) (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 4424185) (leaf 139105067229307))) (.fork (leaf 1153833264669805403740172337234) (.fork (leaf 4292987) (leaf 4391269)))) (.fork (.fork (leaf 49796268086) (.fork (leaf 4506083) (leaf 4538769))) (.fork (leaf 55220799) (.fork (leaf 1020129090227928585098253926428) (leaf 57056031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 15940131898786537499)) (.fork (leaf 44964896879) (.fork (leaf 96210421899303) (leaf 66527500754985)))) (.fork (.fork (leaf 55614063) (.fork (leaf 1084509830362486425114991837238) (leaf 31339772813353))) (.fork (leaf 53565813) (.fork (leaf 921101138278652443468940214356) (leaf 88521357598865))))) (.fork (.fork (.fork (leaf 57465681) (.fork (leaf 132503030849709) (leaf 67626206978075))) (.fork (leaf 123709622493337) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096)))) (.fork (.fork (leaf 16480603444543774819) (.fork (leaf 120407060602907) (leaf 56548065))) (.fork (leaf 1104319288916514748262704726078) (.fork (leaf 792339658304644129070137147440) (leaf 54663675)))))) (.fork (.fork (.fork (.fork (leaf 732911281978543932467369525284) (leaf 123709085573265)) (.fork (leaf 72022507954179) (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454)))) (.fork (.fork (leaf 623) (.fork (leaf 4358513) (leaf 141304224751841))) (.fork (leaf 4227457) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))))) (.fork (.fork (.fork (leaf 70927023349823) (.fork (leaf 113811198697607) (leaf 58203051))) (.fork (leaf 141304358985951) (.fork (leaf 457201197817) (leaf 4522423)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 69826975162455) (leaf 136905641205941))) (.fork (leaf 57662313) (.fork (leaf 4530727) (leaf 140203907735727))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440475) (leaf 464852542219)) (.fork (leaf 64328477483107) (.fork (leaf 48051224604) (leaf 137997233119323)))) (.fork (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 58384725) (leaf 140204578660475))) (.fork (leaf 70926889607261) (.fork (leaf 50601672770) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 139103322218653)) (.fork (leaf 57105189) (.fork (leaf 141304358969569) (leaf 35737416622125)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 15940171481205268579) (leaf 56187573))) (.fork (leaf 138001260109979) (.fork (leaf 45636067449) (leaf 113809185431687)))))) (.fork (.fork (.fork (.fork (leaf 443643552467) (leaf 58022805)) (.fork (leaf 4235779) (.fork (leaf 127007083520135) (leaf 53823291506)))) (.fork (.fork (leaf 641) (.fork (leaf 4588017) (leaf 88521223381137))) (.fork (leaf 57613155) (.fork (leaf 22541129293829) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 136904298930329) (.fork (leaf 4456905) (leaf 16228415060087103611))) (.fork (leaf 464449839883) (.fork (leaf 4325697) (leaf 129207986053219)))) (.fork (.fork (leaf 137997098901619) (.fork (leaf 58384693) (leaf 52212482138))) (.fork (leaf 631) (.fork (leaf 437334549187) (leaf 68727597867061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 4407711)) (.fork (leaf 4506031) (.fork (leaf 123709622509721) (leaf 76425118900227)))) (.fork (.fork (leaf 16516663028424859803) (.fork (leaf 4538777) (leaf 105015642808479))) (.fork (leaf 124801482776611) (.fork (leaf 100617059360903) (leaf 58399683))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 655)) (.fork (leaf 53959077) (.fork (leaf 473577759523) (leaf 583)))) (.fork (.fork (leaf 101716972740661) (.fork (leaf 83022322917507) (leaf 56908557))) (.fork (leaf 55073325) (.fork (leaf 935920755438411884356153589818) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 58384761) (leaf 140204713140347)) (.fork (leaf 4506001) (.fork (leaf 101716973494325) (leaf 138003407855771)))) (.fork (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4432411) (leaf 16079778123998781467))) (.fork (leaf 665) (.fork (leaf 35738356211759) (leaf 4440461))))) (.fork (.fork (.fork (leaf 473846227747) (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017))) (.fork (leaf 52883652708) (.fork (leaf 100615985488007) (leaf 455456154355)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 68727329169461) (leaf 4342093))) (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 57449295) (leaf 4243763)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826572574767) (leaf 56531679)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 54532587) (leaf 114912858284177)))) (.fork (.fork (leaf 72019286728707) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (leaf 55401045) (.fork (leaf 615) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (leaf 4309361) (leaf 822053845287203943693542785036)) (.fork (leaf 35737416605737) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))) (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (leaf 96217938911367) (.fork (leaf 54303183) (leaf 58186665)))))) (.fork (.fork (.fork (.fork (leaf 54494462076) (leaf 457066963705)) (.fork (leaf 4456887) (.fork (leaf 645) (leaf 29140078370853)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (leaf 40134925950981) (.fork (leaf 68725718556749) (leaf 569))))) (.fork (.fork (.fork (leaf 99509627953173) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (leaf 464718308107) (.fork (leaf 129208120270947) (leaf 54876693)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 137997233119347) (leaf 58384717))) (.fork (leaf 140204578857083) (.fork (leaf 70926889607285) (leaf 55253571))))))) (.fork (.fork (.fork (.fork (.fork (leaf 965653078595662189055595044870) (leaf 911196408632676376074215096368)) (.fork (leaf 57088803) (.fork (leaf 67627146567723) (leaf 56171187)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 45501833335) (leaf 87420906365063))) (.fork (leaf 443509318355) (.fork (leaf 58006419) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 123705863954577) (leaf 4325661))) (.fork (leaf 16480616639220310139) (.fork (leaf 120407194820635) (leaf 4407743)))) (.fork (.fork (leaf 46843117578) (.fork (leaf 4260161) (leaf 4588001))) (.fork (leaf 4276521) (.fork (leaf 4391289) (leaf 58384685)))))) (.fork (.fork (.fork (.fork (leaf 130304007577645) (leaf 4358525)) (.fork (leaf 51944013910) (.fork (leaf 87421443301511) (leaf 629)))) (.fork (.fork (leaf 4210999) (.fork (leaf 67627683438675) (leaf 4342043))) (.fork (leaf 16228362279233740827) (.fork (leaf 138004616012003) (leaf 4473241))))) (.fork (.fork (.fork (leaf 124802288115811) (.fork (leaf 1188499817268446144018875940960) (leaf 4407799))) (.fork (leaf 58383297) (.fork (leaf 136905372803301) (leaf 55958169)))) (.fork (.fork (leaf 653) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (leaf 134705544077493) (.fork (leaf 99513654485013) (leaf 4596271)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 129207851311203) (.fork (leaf 990414901474535384244131266576) (leaf 55056939)))) (.fork (.fork (leaf 137996964552795) (.fork (leaf 4456953) (leaf 841863303177095435342177665044))) (.fork (leaf 139105067163771) (.fork (leaf 4596271) (leaf 4571537))))) (.fork (.fork (.fork (leaf 452368769771) (leaf 91819355463811)) (.fork (leaf 67627280851043) (.fork (leaf 15935627749403353115) (leaf 119309428007063)))) (.fork (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 671))) (.fork (leaf 69823350956087) (.fork (leaf 473980461859) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 57731273269289) (leaf 455590388467)) (.fork (leaf 123710025162911) (.fork (leaf 53582199) (leaf 4227445)))) (.fork (.fork (leaf 470758843163) (.fork (leaf 16476099295160590435) (leaf 125909315919971))) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4522465) (leaf 54680061))))) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 58384669) (leaf 4407803))) (.fork (leaf 4309293) (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)))) (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (leaf 110510650499207) (.fork (leaf 435857973953) (leaf 4391281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 57269049)) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 35737416605713) (leaf 4260225)))) (.fork (.fork (leaf 4243739) (.fork (leaf 812149115899509319876720771140) (leaf 56351433))) (.fork (leaf 54335955) (.fork (leaf 476799378221) (leaf 70927023808625))))) (.fork (.fork (.fork (leaf 55827081) (leaf 4555191)) (.fork (leaf 43488321625) (.fork (leaf 85221614641283) (leaf 136905641074869)))) (.fork (.fork (leaf 123705863905425) (.fork (leaf 472369652513) (leaf 68725718491165))) (.fork (leaf 38655893521) (.fork (leaf 132507191861423) (leaf 48185458718)))))) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 55024167)) (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 68727732084845)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 452771472107) (leaf 4424117))) (.fork (leaf 4473223) (.fork (leaf 53002939) (leaf 467805692693))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 62129722466349) (leaf 15935667331822084195))) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 138001260044443)))) (.fork (.fork (leaf 681) (.fork (leaf 475322802985) (leaf 4235779))) (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 66524279119913)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53746059) (leaf 138005152948451)) (.fork (leaf 136903761928345) (.fork (leaf 4473289) (leaf 16223910910703919227)))) (.fork (.fork (leaf 56711925) (.fork (leaf 47245819920) (leaf 4358465))) (.fork (leaf 133606032564323) (.fork (leaf 4374825) (leaf 137997098901611))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 100615582834823)) (.fork (leaf 42414448713) (.fork (leaf 66528306044981) (leaf 1228113899115955196763739390064)))) (.fork (.fork (leaf 757673105447744466510940487698) (.fork (leaf 80823165411331) (leaf 16512158879041675419))) (.fork (leaf 138004481728683) (.fork (leaf 4571545) (leaf 56498907)))))) (.fork (.fork (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 1188499817268455153417690808416) (.fork (leaf 54483429) (leaf 478410187567)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 135804653068439) (leaf 70926889590897))) (.fork (leaf 4407751) (.fork (leaf 136904835899593) (leaf 55990941))))) (.fork (.fork (.fork (leaf 35738221977645) (.fork (leaf 442032743119) (leaf 57826173))) (.fork (leaf 134702322065461) (.fork (leaf 466194883345) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 4424081) (.fork (leaf 451160662759) (leaf 139105066262651))) (.fork (leaf 4522489) (.fork (leaf 58384765) (leaf 64328208916533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)) (.fork (leaf 97318524526737) (.fork (leaf 4276531) (leaf 62129856700463)))) (.fork (.fork (leaf 139104127590573) (.fork (leaf 102814874558491) (leaf 463107498759))) (.fork (leaf 72020360470531) (.fork (leaf 138004481400955) (leaf 4243757))))) (.fork (.fork (.fork (leaf 55417431) (.fork (leaf 4555189) (leaf 41743278143))) (.fork (leaf 767577834835439091427274178582) (.fork (leaf 1178595087880760525202285363292) (leaf 84122371432583)))) (.fork (.fork (leaf 53188935) (.fork (leaf 4334095) (leaf 57252663))) (.fork (leaf 141304224751857) (.fork (leaf 950815326183454880137596502112) (leaf 120406925860891)))))) (.fork (.fork (.fork (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)) (.fork (leaf 56335047) (.fork (leaf 124801751228515) (leaf 54319569)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (leaf 476665144109) (.fork (leaf 54628696190) (leaf 55810695))))) (.fork (.fork (.fork (leaf 440556167885) (.fork (leaf 29140078338053) (leaf 66528440148023))) (.fork (leaf 139104933028021) (.fork (leaf 472235418401) (leaf 51132995575837)))) (.fork (.fork (leaf 99513654517813) (.fork (leaf 133606166782051) (leaf 54893079))) (.fork (leaf 132506252353681) (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578791547) (leaf 70926889607277)) (.fork (leaf 124808731320451) (.fork (leaf 128108474425541) (leaf 116008879808643)))) (.fork (.fork (leaf 452637237995) (.fork (leaf 134702322327605) (leaf 4407687))) (.fork (leaf 911196409186092210184164016176) (.fork (leaf 467671458581) (leaf 26941189365801))))) (.fork (.fork (.fork (leaf 460154348287) (leaf 138001528610971)) (.fork (leaf 679) (.fork (leaf 96216999387271) (leaf 54155709)))) (.fork (.fork (leaf 475188568873) (.fork (leaf 4465183) (leaf 118210990497927))) (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382)))))) (.fork (.fork (.fork (.fork (leaf 42951385169) (leaf 66524816023605)) (.fork (leaf 4555249) (.fork (leaf 123709622395033) (leaf 4342045)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 56695539) (leaf 4292929))) (.fork (leaf 127008962797667) (.fork (leaf 54712833) (leaf 4309289))))) (.fork (.fork (.fork (leaf 137997233135739) (.fork (leaf 1158785629216065251710269030484) (leaf 42280214599))) (.fork (leaf 4440541) (.fork (leaf 67627683438643) (leaf 1025081454921766890906921844766)))) (.fork (.fork (leaf 141303956250849) (.fork (leaf 4374811) (leaf 16223858129850556443))) (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 124801482776643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 931005867666333557035696324664)) (.fork (leaf 4456951) (.fork (leaf 478275953455) (leaf 70927023743041)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (leaf 43891023967) (.fork (leaf 95118293082253) (leaf 441898509007))))) (.fork (.fork (.fork (leaf 57809787) (leaf 39058595863)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 466060649233) (leaf 881482221023039860632889884708)))) (.fork (.fork (leaf 133605898084451) (.fork (leaf 990405230067978467210733617168) (leaf 451026428647))) (.fork (leaf 4473337) (.fork (leaf 58384753) (leaf 841863304062557166928214507588)))))) (.fork (.fork (.fork (.fork (leaf 139105067032699) (leaf 124807791796355)) (.fork (leaf 50064736314) (.fork (leaf 85222151577731) (leaf 55237185)))) (.fork (.fork (leaf 40266702889) (.fork (leaf 139103322218709) (leaf 109411541508227))) (.fork (leaf 4440477) (.fork (leaf 57072417) (leaf 131403384938543))))) (.fork (.fork (.fork (leaf 56154801) (.fork (leaf 45099130993) (leaf 443375084243))) (.fork (leaf 62127843434573) (.fork (leaf 57990033) (leaf 1257824460501553204927940493436)))) (.fork (.fork (leaf 53286355050) (.fork (leaf 55630449) (leaf 1084509830141125496230477217846))) (.fork (leaf 140202833862863) (.fork (leaf 4489713) (leaf 123705863954585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 4374835)) (.fork (leaf 119311307448473) (.fork (leaf 4243741) (leaf 127008827564131)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4227369) (leaf 4440571))) (.fork (leaf 4358445) (.fork (leaf 625) (leaf 1178586625400023222798062420060))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 822053844696854088489839919116)) (.fork (leaf 141304224686305) (.fork (leaf 4424089) (leaf 461630923525)))) (.fork (.fork (leaf 58219437) (.fork (leaf 457335431929) (leaf 4571575))) (.fork (leaf 649) (.fork (leaf 30239724216359) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (leaf 577) (leaf 99509359386645)) (.fork (leaf 4563499) (.fork (leaf 4522395) (leaf 56875785)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 133606435217507) (leaf 55040553))) (.fork (leaf 137996964618331) (.fork (leaf 138005018534011) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 4440501) (.fork (leaf 4505991) (leaf 141304358904033))) (.fork (leaf 62125695688749) (.fork (leaf 86322064891931) (leaf 1010224360840251973481320742936)))) (.fork (.fork (leaf 4366867) (.fork (leaf 46173003905) (leaf 443777786579))) (.fork (leaf 123710025113807) (.fork (leaf 58039191) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 140202699514015)) (.fork (leaf 53762445) (.fork (leaf 54429248413699) (leaf 138005287166179)))) (.fork (.fork (leaf 123705863938201) (.fork (leaf 57629541) (leaf 4506057))) (.fork (leaf 464584073995) (.fork (leaf 29139004465157) (leaf 47380054034))))) (.fork (.fork (.fork (leaf 4374849) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (leaf 132506252353737) (.fork (leaf 137997098901595) (leaf 58384705)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 118207768879239) (leaf 633))) (.fork (leaf 437468783299) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)))))) (.fork (.fork (.fork (.fork (leaf 57432909) (leaf 99517815234611)) (.fork (leaf 119311441666201) (.fork (leaf 89619258433539) (leaf 62129856897071)))) (.fork (.fork (leaf 132507057823917) (.fork (leaf 87421711769627) (leaf 56515293))) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 127005338427527) (.fork (leaf 7129) (leaf 85218258296859))) (.fork (leaf 33538661785629) (.fork (leaf 980510172086854270676569718796) (leaf 473711993635)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 56924943) (leaf 4456849))) (.fork (leaf 140204577906811) (.fork (leaf 841863304062557166928214392852) (leaf 4555257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [8451416384296620163979120693,8451416384296690532723298359,147384471650,109803245667,8313575523995877288760840310,4476647504438383016675815592056,36775956601,38923702394,40534511739,45366939772,49125494909,51273240702,51810177151,52884050048,53420986497,53957922946,56105668739,57179541637,58253414534,59327287431,59864223880,62548906121,64159715466,64696651915,66844397709,68992143502,7933077041267435314578821263,7959673704446862335775182992,1907260625043,127989809984170758293,15624128417435808,1038482444534174224814244,303476245283290184458277061,1761687081162,150605435083,133428187341,4375833734901535458081057751378220388559,118260847290719539409,103009051139467647226066,121467608145554378968,121503834853592469722,252573684006177816238196290913606439131,8153984033592630577723019486,148461097188,1840079802598,3644632100508856551023087980783,328339924373105307060460657119346495728,15324652449206516,1797660381431,15320253865824505,145237709060,150605697292,148997968141,126769088193474859279,567164715057864448183450861143331090,1846523040019,121503641340619854102,1834710438167,15223485031092517,25151980588367353846827924534792486,337644682622688423273093138116352282919,121467801659600867624,15421421283807530,148459786544,123125328636371276081,119089606531404501300,126764729727234609461,38682501290526603175637321275183071092642107,4721985020816235739213540194724495855935,32129357318943664109058115315831104,70581075010332554258768285503812,567179788214572678761046820105851216,147386044753,309730488805481682230601140518833459539,15025548778312024,122296565148254540130,127161046494980149604,1051739115552189626388837,8398524109233535368553402726,8345329897430965788102201703,126372767029025149288,8371927150906203168004215145,8121673306050084797419721066,8148270264377416997968908651,27585295333006009325259093646643564,15672140537237885,128386126751916298623,8451413137669663191098036610,45110495644783211040979675639320963,1041729071504341245628808,121503834854666342794,126764681347112178059,123918058929422537101,4971874301383395579727426818446,124314230557874655631,8451413137669733559842214288,127161042247548440977,3367337155829698736964179202450,285804384960600707011213509683399037342,69235813985132034476676201386400,8533844405090736984523903396,1870148243877,41945271053836209382297112546185639,15122317612913064,69235813985132070505473220350378,70581075010332608579074835452334,225985960004830868458990729612585734575,15623750214062514,145237971386,69235813991036703948119510979007,4736615763168766612058005986942802563521,4692738435204877347167925724912848835010,536111811079938383627946955227894212,135576195525,141476008390,69235815202176403069772645077448,69235818830280045900932190638539,549169008486529847832570688017600982,147387617751,14590089022247384,15623756119839193,4736713942984869075854294350433337348570,244597423456874819511909412645270720987,148457951708,14827588903342557,127596536656289436130,249914985150582943811691784691282252260,1038482426519775446143463,24015571421208787734643801228251627,1798197318124,1051739561584473791107565,301819652241779611036573086726936753138049323519]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3052422913987165938519296907431926817845253732051861531116273284760890610144696272651822175958878738454215952324985941166536338354972102672389779726951183695110598629324113807417677491001049651693165659793760517241964322985345648709828249981114512698911611683039507357136229039582619298097602410022604490745672631776303104653862892765334182112376693187839442809530315828174155376837673849950951045444468812531120677158825634431643910365801393664141979879004692621578570962719749648228570672849762874992183940389096290942722278699667923297719449191813503700426163414355931709058203985434653954776512214979739326326842459390527109620423237169859168588502695072537733636959019316322156029739203177739426729191143832964128627143147091592074106626690113206011992534171880792641241813948662400003056003967635553529023099400452943449827416867279502485045840696729692473261562314522727401443863746552119882326541509852853237871101035260217296983164911538647456708293032263374478717690678859202981401890742753931326818244802538953711932050336979088768656531369291664790810309762855861695658476187257772106984982717003674314253268630639671795987624153558213351048884028241345480412864715991898984296079090365649655584847898620382180088192441909611227561949690198334725272995941356545002344314824884485645966528621021270117952820825308142889654646234467188675298675801575495942862533137224703078177757285212419031658514849738446061278340900033961772626533995210240465800638519110858076400648424604602230357268646589821810812819017188279461359998955771628430411761895279849851418804532893620793432318385487009832331523518371626071017800250909590375567486028280911235963250439805479250416422653494553969731988329752470074009200291983527657755615515343976095080062900168335578323100204904948976996701642885174313405435329616725275623168222087799931400132271917360071444872647705253444817995262512016645375696828925340157110515211245453426040927569023588477816295706605804204881252152952083647477242404333753095294580641821344521491899103441725373679173767324362947741276178147059306207664907337100000133503948764416927323128114560681557229628775190698415099707491687725753558579471039720380007173602049104382802283631223200844137482561330294188583176083980649320929776524893323429881092489729723362245652333422424119615425021855171327359094718132475511162692602646793378030708773944845948269403476368362348771840041037296004760908456906327523285326136943954532589626301816035171792175516447369949318440089150076050643369604790320413619213134397819753152183028630594032090560910136392090558093979589580058231600617459054330790337284192361554245565472168710634720793413122286821283464315914676878434646058354680713064820041121454095965761521271630594392465114721981993429263743266058440924182813478499032777210357636866555450615871245684938548705116133849330033839529619949057271473534617723261322245784647948709233011836619210622015829768429256508876363101710322307901225281022147124230366308503991418128319259595207470386139121464343275773352278014443006196560932122100846423176218754572023670931032747327782660654569732839000118794245612133763720665811033569333996594569705407836328638871384182803956756978022049889328608747225860195690170513039927321725898757159471604367731259941603336400258560296451855610941751777023146187025171003963471884556742192224529084468117617154878658560927235948734714533963458686746821690578377174728520515572627733286856545398876703112046178730596241194)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [576495316749756603471949587488772608,1845984662038,1038482372476579113144855,1845986103833,1857798705690,140938351134,42269611266746657269405941041074720,271180036934751020713509114522490376740,1031694024579704590012968,133425566250,99063206460,4391787066999383715969717701349749133890,64987088914678026340640730747462,3803107770711970567280909095495,8451637450077511537241461323,4991683760158820886944415486543,128386078372599272020,4510083166129307441068690157671433736814,124314375698778886795,36957532869591254176002578403624722832134798,4337971620718603565688125330063,123918058931033346708,4912455596463784758257938600597,303467979844908465599124122,69235813991036703948121926898331,8451637449356935600889205404,2931588308253025844315112641182,27585869709377320450984302746440353,30506536735829361033118351235912354,24015403004543931401038843736167076,25962752096817538778953089885311654,38620193939783666787487944146784936,25962742118342495460176383590797993,3961659608259324778411347677866,3644650234838908665829292249773,3248480404358026903089244672686,3644650234838908665822849798831,4991683760158784831759117456048,3723878398533908756920509665969,4516285765982939033117443494578,4516266421989107470946063880883,4635142516864261006841076126388,4991675297235325671585865274037,4338039321449945700459967353528,4338039320564501984921908875961,3961620920271913868842934473402,3961659608259595000986596545211,3961659605898141536976525071036,4912455596463820795857493037757,4912455596463820787054957564606,4912455596463820795857494086335,4912455596463820795851050586816,27585315112239720600590357585597121,38062793266629744946995662886192907428139714,1810011361987,1810548298436,1834173502149,1869611307718,1881960846023,1894310384328,44947780779418154409083135273931465,44785719597174923942692205560664778,44947978874004137306083783570952907,43812421430149504133847051557016268,42999599746691952033254819246707405,42837340469862738669863241236419278,38803181887362579871762539768573828396356303,2885697494123683176276423204935830140752592,2874808458382213145445595217498013557986001,578212002633638396551788109022761682,578212081861802091551879200240177875,42513178522738456154167635582194388,43486734183713736334517103643923157,38803245693227757678421519636638503999541974,146312958679,44217812128272677170821682524656345,44217990394058842542234905365320411,44218069622222537542325996582736605,44218049870799285927118155486925535,44218168734806821381909232891007713,2836696833287068037537697261465655518302950,42269433000960491897992718200410856,42269690494910352269497032258491114,138791326443,145238233836,145238495981,145238889198,145239282415,145240068848,43893095480028267547037878207058674,43893333193531506056603218662593268,43893650181148394655126076870431478,150606680823,45515886342906384077954306606961401,142549750522,43080907650892724086363831092515583,144159576832,144160363265,43567507215594198805125342282715907,44542132587345121000604190248211205,148458935046,148459655943,148461032200,44866651141003547727387346268787466,44867086978116139380684467528078092,148996068109,148998230798,45029366006368604359283886634177295,142012093200,42918648374063510722972253082227474,125503519517135868692,125539552712201343766,126296249811261002520,126332283006326477593,69235813992955435547764557419292,304718471399322705080992301718205494889761837854,124314472455802131231,127989809983096886048,8615846824533475458404848419,8615846824533484254498001700,8589250456465924819005477671,118693294010553799464,123125280256248845098,36843219267795729181776880734129774940721966,306680969643900624327547190965078551927084651312,554523564621892117937061686239761202,306681002311007848737646937003958553151881188148,124710789224084607799,125539504332078912313,4586521565243464228630873813984763253564,20718701016606833948786127654228202444339554902484292416,125503519518209741633,125539552713275216706,4601143073207005451210001295472451392325,4586521565253371375722615702271308927816,127125013299914675018,127989761602974454603,121467801658526995279,119053577583770800977,119089610778836276051,120710959421247787860,4391782442639704644331782232165142598485,7991968198422224904444121943,543652193074331871110774166021542745,4480842665706300445919923415261466694491,3010980567480841843898038847222172389315422,2809491526494179930738370205830041006936928,2858492187330795069477096149300215629386595,4476665639506340921022762554213,44217673442720059681730677082297191,38620203875944978200125131056845673,40080557174451331428278888808518506,36186334530543126292360011998663532,25962128096456232452716146101064558,25962752021863695240988312292725616,25962752021863695186934120842269554,25962752021862809743218582783791988,38782482959815115313539482408293238,36835133924361464179374987161998200,40729594281769217737377141439009657,271180036934749811787599425701745005436,2918412455503597612644984853413215176397694,2967408469316297797656129390274429104001921,2967432401262328468139465179081774431310724,346278578495595070196581451335937364871,356912402461874397179811907818180121482,348937034487164901942389065456498054029,212681753306747125441132805437084668818,2447661063330048512720323292452462393105861654451097,528804409456555926211287964400587674,4393631044447306821267556670860109386651,69909253375505328485190044750750,8533844406189608695457747872,40891873363218994400296418521289633,1372732979283310111583281188133386257158701094367513692023657386,69691375927705657841269740213164,362234264541587750314951799998160933806,271180036964486970131713954655714939823,8207183557138646914501284784,4391781874504449933250191764765804696504,220668398964775637378800500119395767226,29856826158901496777631729706243003,1051738321682768973370307,69451851455214804730135746548678,8615833542823685997053449168,99063600081,568949567110239497726448377653203923,69909257002875334939249959605205,8615847119681389467405226966,220668398816215579109637179356989494231,23684758059905810418489893410295223799673426904,29856974733472189069246165476152282,37676166691609778661589943282410315285894110,565232676908339335781865885956936698,36711272118320581805234073710489597460452351]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 15307283826807907014284398345624507816641134526007255091201066632898918581343522722767927736622667313316917908231030044529690702187702070120169917348334094834237447466906208202721432085487988202780459559785721482592890201409375416692155183866341173448472817706454110192106358598814122713724035864957026015137375530609521383526875881382364796124745325256680764630914096237078862591603468143134046856793732071184952359518011595976512501042632113430102110420588273590800703486452667939709148555577756664743341149895193536072800692208172191904613698706577424045503632376287509458808066080812456934883939568326311746350222667521164395308935338007391152612252998539092291855339384886315532834718914892547191313590440113679071626831550797942127023530514298446216369215217661707065786968688121385696888893886659734243690160109168967209857189203651570043328877168643164804157002495693253126573984656487078824889842790335362594522085097666165026244465810139461920948777308145897171679053040212024723161439943176903534448447386181707324677117957758051603215133826716079766383214388996079425806879631935223421166998257776588519882415463161406282809566381241135083134147317013844276134861618692700476961560963559819125796267064388269980201062355345169085487614588479077360704594876223264102730802979883574048171393949531379055839790962679186048703307434940615957771121907848084901529306727774469717233146539603142963600810668854861230042893965150325554605222669472665911394740025833617880040731494178922858838947413511563685324411458367870933293011696403345575800783472951396040693401692874673137707969376450221820971902283377453815892573038554672145477504824584515033933854328639986278552870999678627107095700532759265338109244629357206917741784022277871210253400432372380341059297923062074983066304160617623910884573722891075772168660554921878421124077769787347671074192326658679742626347557500408907863360972193115393547128396753706360696463787110110242948099867131481825944030889901020218544702533855714116268094072791715379139566611983181097794575354401136022581091283505809593140010303253561647495211629470918723642806289370563161042824506515615886329819815480444916360430960433688708861048592297308862020231361628231265996329079342174677385734642548176562680878976878085218227054898547099187445771757868649477203556031445828784001626776088430049133904724927519406572323088986062100339341165056655258130729811272644685381176286225043367966001248703129955227546932176332049233307860057091548390381696135239165673547657217613375372050125347083386066277478920108326725230565148385111884804610596918736186726214842894792513406663068242264406723864178969366507006767334110548311923166911878757168843536024460848916363886423316623439163749815347926022694013781187049528426808190393645617705697101281602348324532011367779011838724758099265388258620286065105296776074400098692006103071370958384440321740623393132980758543408776161134169217554931482680641177800053536794361153119451778525893443418284511918261255580725628043864580560556087155715020039431235649597101944967914525101299066735116346202148165281923618732685843058940467573441316205960551134632785318600957636712989143919923163660690191205122271562571971807066954854928665115628137482799738127338156962686147802826093834938888380107330906336403489048180019117869751550479184734103262308699942862818873909669849363271195558519712746080330522961800916895482739114066756135952667417456870185049091145183332298862510857751557650546609965382742366400359012561592153978158871327612961179812033626038727440244581741307424975322707123025852860925938142767194877538847752851144374253456064953224204871165757642087539302782684829515817535060141193073144991446622816060034)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30600755633355940208287539752824830126945647043871465400009338703879653777072024458254,294727666776302586976084801577652493384224445455,8534839054684247048303481877,536331471165347983835383557687186455,8533626586927744031986619416,20581015502350256091479910302416366243220251417600168985,294727530658701897982952570887045653203412685852,2415139797050136243967188536940487385376172139451423,300739710484288531277291737538220368965737845796,2529137504543196915683250124706406476207666854204462,40242836246231324307301269463536690,559878120758468183801602772959040568,1393962083591657975272665940582864705295418,359576782283967649014792691971842217020,212686864563100137711684613937781183549,559878120776602071095822210579633217,3644632099475280368362979759170,8425041082045989695397925955,8424816769656296485252338756,8478009210553350222332924999,658560318515705160008296009703722559315198462221194313,244587119903628209580067151134613476429,1041729107541934894617678,1048517509358860717888591,69909257002875335211928843457617,8507248038050211569595913301,25962752021862809743211984640283734,8507248038050141200851735640,29856826167367962137818616701555801,29856974723800044138110248872809562,8533844848983537250784547932,38803181886794910097021160862064380637221982,308768000409546273543840592496211931698878583906,38803245692984348953718776250015560152552550,174754073341085587758914432845778500804036202078014571680882,570911811031784087796875900380320883,129130599542,570911811031785120832558426624693367,2967432401262328474184832146917868686906489,3169280043742926342063968490619,70581019603985004606720223253630,50422119709698020891835324783470346549778646277686056997753989,1747793259140064954454898517683997241644166,3971621166606895749334604190855,196734100451948944288804873913742070921,36961838242233895130197110287534827537273996,300704261040337002625323026223789403056925414541,64551319513739737081937863480462,2480176932105460650373977924332829638355048286229655,536106195756114299248672129610257561,1048517509090578805068954,4736713943064097238368702820807143462044,24097295301075433179151019829531817,25962128087993308903481781278217387,8615847119681118952646284460,271180767418438420582623331999615292590,362234994718233369408034506071582577840,35536663516926800410136914683991218,910015046636752696604320808494055418587236256774228684961701106874,302755973175350010536819278022345731182902219965,2221506862812869276928591581545175930639552,2482854356379633701165256825573220401910982,8589250751613829999698678991,568949567130793450269223302164747472,359574915797112685091926811352596944091,2836710126865199154669524838850506661434588,8615833542823565050775147742,302790409756201349773060059964295500717082383584,2529435344557651205417678301066281550817191323079907,4736604647715057388942800685714453140709,536331471165347834514038716812334310,36722161153980922197639522189756775942427881,8422398622869162047550100719,308768962960540679214244077505392085062929716479,123125231877737223424,19784816083004881314003097252682906644946881571677377804,11565641452751813537579079562353625146908077204261386168417965722067358054963476748592803533038474557845015961398370123715525552092862092797450645563804587306,38802204917687013895478422843031132371424568,167569943760169691355381004410813752093386908653055734027577,20721134053108009951974941754012283573166836138152924480,8451637450077722649916708169,69909260629505039908664060515660,1372732979292289212178484389980790349057734826825017000619775310,24015403003335005581428613681812815,11107083394542825270492648940867876836627977553,69907498015659915682935819310422,69235817621356081910089396622682,70580937397474190655024633320800,2221485593785732865226311513789399848195426,70580937397621764607614309733738,271177359656683338692977124710313366891,4736714104946993145761260024629029115244,52155271879645676193597571543122532343440714621840175936413654618709888690559227273,70526136065858924926809022375046667788285182780477560774405748946620041184862076882334841927292319887304741070318199739867,38802234160702921163622904360303588893791708,8832129678652614258888119817047789031479514589,2221512845718262144488152022644055622817247,93308788475624472226756744105132385767085955656718701804398486109656558,32453915510864816127593618721707503,567164715066326928920753265366275568,567164715075998335477670298763924977,32453915510864815857366645963199986,29035336325413847669898137764018383618314472132419195391540387071054130295350374483241249183231]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3750946810025926203865915258425476388478911057559798818238689970635765205462272830781375572060389888600059060975975904201860519483845564671182997658182867013946957738578071768319965170511607722609339163308780910660541906845555261250460882285313526132590573976988068513091872708753506168133806659740983822555049767453871985310811349106971269500567752135916035776514060035915006927705000622502274061628804359120839906992002561396254162583619539176220246483015673944106578878312368796966832389094195354885976510195926030636758524670191511292761913597498886478066655858255512044563186654865104564133325377249937877821383103135705145407949134116372611777153726517420720134162901717215803391647159713769961938423578415961190583259175815708268841160606240922673813329249928579784863257992370144683097855928642356208451336650581703788862912080299791811949305445137529558969359449458160633779644050851106794002043593487951200632047553329818115062001513423338441249319189015715563619271588730264504817574086116355653482477307250169402912759281468752893020213437183425569266423281270007783029708226489879251402135643602315716052156232376375237640049580370857450539022581780618862207474784732002382693947880009536809463571793558802009874445562342276869711333629867762139474943938202618572484666889506228268869967037735387578953173747315635883892658718423295352997326804018468643663307757614717318262123182395782893975316061000659098565546711052974260046767810913192921161625919651745925838577849985270962529449043232414216142970075897315901996579213439835641308201542608596073800942430732340108790736126096727535912520580153043669255873886538056820831437343267328645539383634715404007819603757994497478572897713543151469866990595682537855761909892760965825492861108754813735270647584264455212588853729382905504185998050577858708128909534967495339280432779876789893631280392892987817427602503350503069113991355524481624962071972150148195449280209502617625762275279997807070126990716149288300884429696060546798254015812232823860439573560806146047063894245208599928538184456551638871893578574560750819403336985270613219246069207745641251381032510562102445686099036429822031365915293128242446184214096043017398019341969517845072552815429322469345011513105176900739136361176022916758337904880801783181194435334019991053268293379709185736981518712110437048354118119133399236318245825512850314641700686535610565756653743554998530970979153789190168266939523235524063212175665902378702448691099960374885023535368812812181701758931173797077276152993023877761136330378841649287293746288172556154160241370599670971206384091804967278293445670957167683981467299559439252270808929513024772271196313365095956654094974738645762847096763641750855956236915984414469761777512026847915229683203242600326956692856724992022736348836125553162922797542612727626749102970523662365631585851654055517790005060230971558283915521687236338853118035816823011833588998700878073530091833730100360902448921164219948691618414781053281654470223110572879200664026136170099518395020026729509230090956365257195817108889083588144127135937153123182606394620081141944039455097167410344345130397660314812355041970930713868144102200677094459542905743536275461229697311339255092690015083686714429034)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [15913076309493756044534073842082991242480432334084938837087246303469094950954361899283170781790331430770234,352920174848340596924504339824452703826,74542293109938543039928552055029997238303647471193,351590946852555681051600532764172359309,3169281252668745956693143197383,29856974723795912049418941108754124,2513356829225651000943386245091162480459826290595547,45515866533447165894775914581726940,20185907669395317475012784219724102091681090396104005342,1458263819820089092849504016474909568622734431383563305782382712018562013909883370519816149957625113649235141425982206445056893546907338378311142832445169,3169205088866370713557492832080,2575974496538767796152552905889917627898581439623483165947997098060969172484536673560968492896123682972678900278139731124947814258789520086909,21104814647864969468258972956449149790920419262718381516787737062673063609363087160235064195115879577856378822144418060672116466878932858754406271,4511928703728337118676194852062971926404,4691412761840033233480636254365527578501,21104814647864969468258972956449149790920419262718381480119099709891234360472082149848169585409198290412063413245569711163877760758204301767186317,4660840517936971705478263832781708597135,177985746171061950096070353849005273907907003336307393749658939054033083320997670553968258493028962484056108280100600739838574664149782393925532751800,432720935326250336518536000530310868870693741091101013478935842556101553067145090406338,33184082256596276262855719768004547,673533403013184055913664534773994393347901601685968837,3610490545742072752307221778148550226066383701003742768308420012318570536830118256916251915937106426223300619403449229186459911873599983604098914832544589290698927285893063583569919]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 16543007130529159895976614851174883086996178820302525436917756055346297535466065148593637490371180628131166827530339138330144194428087433448696737072828374307761239028277779889335568734076494809837737096137503446427655324977338645247424140485577847383890365938076007452440066408841735640364837808554618377817229593203775402747841410096482247286159919138037335474983420298210279894289964341117089405192141021816441431753444569450653865257538893837218646506560007169537118540362665368942597092861530254818543602193956969564899847170548110564709898079994725314117837745817520682174310651515145461503934856261543617479101246879307198831055532765433710752665640615092663836046212265347213153866408661662933553593614751026215358775464830139213747860046525201824184276956512539299113898976866416787969227483065708213841585761265305348851293988705960646181869540404235153788323906976718457366399045612489183503405178916605708202913089925498318410350345903804725731244911325067419777002060030615168574888206894611644127243260245116923144453152049397294680524004194786018385298910319809179914207905848336249427756436864037389762313113933813272940338831475253081021880541700129055092614239689052947286048128030189942559020791163807571772419234630131399300917857877059885149887124393350815071444809684394543761855301939186672938400755112807527065566460524206415287928890224975797103297319398904856791834707445644784949517732930004826078548376121506930463363879930286802024395177923007549159070279469720071039028979652579199179701457423839828946339317019123308280517049421811563009756711761996582383555733609550827023124603143690586111547171305111767936678072413615697767832129818808957078504710931060450175617056823377014479259155978779842021110094733644786941450859108567611172256502889861285001646541281005743852527449123144757435312969982222406309957375768300367569417874887451755902485373769738627775176188275222140328760621994896223079146286808823278439392888119124648149721100618720066578439607847489284630778144805931685541187988393085964045825075249055280599541167245176474343605639468576448395818913597266378966049122239647692874123344913818137708900641062016061658156061404787413555132246309943933670647274671643516336281874283570585635051602039700988435245698044177872335228049922028333025129642359097673979864889829320259129593433366584926346032319487938574100810345451701462790201775623756235207030192681592131141115584764069762941309273548753279467479945519928864061557833608854637910991187691472140871042547382572855223053848367047791030945181851193516564923162569052821678605629181093582045106744417948307202319812400340032344174514621064052915973228218088854432342712026691034091715438010496962633710477320040590321427289391581219653611497647646283317139054843669185576031229671076350667148352813165012320568312013539518271344962376085740211281)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [133425829960,35155570681279315644480720450006599071114560620828698408556624,25962752021862662169265993644677399,70581019603987148333339675498779,4685670064870288616278837741345938043149164960938820570458931584838861807414951284203858054358349404400244763865615250295181383965,8615837084598515163938789662,559878120757253355600389289494288683,1363493085735348270605958535222651769981133281780876067033160000,544464754389717305184439540447194793260509284662328630027934565126202943041422763597214384687655969129244691322030477119953225,579418088739501699854022062359427561991436182274064999497610370176337149253042726007721264189655914815561076657853587190290774,4601143073355558255924246935057416067416,570896480361783624690214555511232859,29856945022911246220119567628671325,3644650234838350151290476468574,4823762012526714858798968854420135803934473909855473888690837441555954397596251241064050945053187672797841513963253127798816086372,36659106227053290141244281139131803381803948548536169855293522572584468521729119816258923828434623817170137502849242502988062722726249,32454083909395933011165300513806699,334986226591504511008185324701949401453,29856964829951874786206165306415471,69909253371225737901083247810968,2626957735600404479768526116831114637641018583696700213695738345615598783542632109481373962912969475575745076143365972044964688061748987664841,362233209648263652449639572422368467408,1392033865684947530121220291046376156815210780354085604936924047522624184180424452392795085574853264199263450175263525579945739917786,1392033865685078672312922925767755182932169252417734441846957031318526791302238025089943760592487008044793053771629183103632268171759,786277160584575209097685314751545253255123593903953499665395880089475337433593297907791240787217913765258867830429028895924866174108467636079291845467015386014783999]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 687145585364138253201784585753006507971921996984357563588405293470947054387412259761618529981313589904204449894215756760547457943732983188947819638956231788406974796254336787001988080456509641198548200643876272279331924350803040197583509833688045201699802010117458854657641777521603460544949499345557816569530522635942594559910306966261012547064397943728617813293155151416779962462732955582200649714725093960562996921968377462001857452021970394358334425103480419878744491856505857033218533460489912612055262415941730468157937917251848899130747731028364128809106491963875062490243525942596780187815920946253934191419296330746955466753134210813968884216229784075846997043247007567756496523785907598516343840033605582145140535341738196252239765373575581980001523047209976861875945595508870185835627510437927650081530364929680668502842532046442306854073819517685619233042342903960192622700386288031237928676407868413648197896670441047969352422320578060884881061736268196590889770037018123935453792082572555656930460009384424206650195343954521615843692524818634476977017012419207081911705719300324083903347593528368023780339003183833314217300671822994324676603477580367253419627814235028852033709222522778750050249892125734212712259108614172631794232460882935896078005618128585199446231086107100498873487767537628603332853354540218211721959380423843210059791305678881435962812698120934046761540796201127735846398421260576532889979649768303318465965221816809251906049766038552286870371668820457749766469485081020524045945416091751011652213756263186788871030745755968773826862950401649736521348607575944021071626460140476401524745357424064458254199491259013590567190787308660471680199351234896963227302660412329998706831788549421385497750277463901980319724698962939474396595906584678082230501044875463272042047806363463383902587926640018015352368319268173361755091141522345938608991023334227910510924439542224665420723444272086611764466893487313895049095407816722825685229144970591642938178800676994741025021879292267161031064321468992949496219724801310071148269945752351630806154376710171372251575443840471026804154096003828559748634310688071936566670539576563614660146651198151819584591887766326155078636090382232958371026130309912588271256290237993826206852544840329618692790075303381436566270946933282910717267356829083733839026389154735906075784368238335236194138869624893981739056677088042362256497291828414814561635575428117230790614199644281867331407737613383872350593904760566143677463906917708927037881829174632203506645916806794289760908820082792542979018668824610470911541828010166013521203346039492747467864265704255542904481166157163312749576963550759365502841522107788131847901452664844401572365989566327172142464325220829528959112164512025131202945621017435419490206917091964222350231084581310534934545055902174563946836174386885657215270717043396674505344386934348371102258901381695036197803878221437636174153532)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2931567749430542671314674817566,218001829662727834747757170540064905778,38644596311984993306193232948451290684790549871852684479991179089452440430243384944071116970456583276865662372295800565113833260161589,1661570917735331287219096642587485280662355103484911144869375613673057657385580992282636195656237061079175025135105302040730777960661001588283958,1689008160853342937690223961989964281396473641848177492874973672888515026183801588553224823515193533481946941521914539937272801184404746283358775,1710348238834018665834434099303003504189676949464051319101549941167204090804639830097015978516604123128547320933877280523472152580649881046194746,39017177862751398093149882491454286562240029629810625592447499126310835421959026954652133035891907274032509155003685738590141497317948,4671454717317447738163915754086762274958025118340160539476915369350773170216249520379954147407035304648058824480756622081138989633,319665597566037973105169615542962515699495075975587704860323543486176360849758100098710980618959240646561331395168160181833715933608254018,319035490642062548138483437298894510665,25962752089563983969351706162403914,1631355905219590851800692045249471660308529923433568845,3644646609242095474844290685520,536331471165348278983293135086525024,65442653266986685515460004387427,3169281252668782003083959245413,24015393121575798863379501210180198,29856974733472189069246165207652968,35536663515717579442617106156460649,362233209648263652449639572424784386667,38944762012251705233224636356893292,3735443802899895044956975067483499771355669805160090991212077330854906504267176558,2472506591164674526294786343505337443062614201571953,126764632968600558194,69017936546041208619382311557747,10036429807740212319986471497840957304743926395,20185907669395317467037416245014607887275874380714973824,528804409456555926625603736955886209,38268557044595090116174680987914749240775324199652199782117695990064029611860674211325113635866629543526967995143323484985019060034185,32453915541088109462127916481747596,40891873363220322565889516012083924,316585083893671599324908543924462496530264449529532490436705943345067449173852942510620880217217021447470492519330447636837237842860153579,319628721047598008170859982337309257067523868522872466475341581131500274751769354589170615699963299455282740558632518267532029230179261166,21038361724870503410903033823716170416843693866596980122368089388414685820165652695049815795283842182369185239271758359792877431533701272919186161,126767874299082414839,4393111345978286617377924576900336950009,4391787553836647415345817546775918123772,2177945404314358443975103527089487587220224,69691375927707477293315879181060,1392044698161444118954279398542437302147220242669631823992342837527493387104445442137135345108721277103296950790230359879610947181320,43893620459703576591626394214308622,2221512845718262144489037520402789209742095,20179921358688793749148990524321777109569992686540266257,8207183557138646914501286674,1392042666323060026081629282433579669409983251289909004450044225764090589909850283614344766477561194819866850821786795863063232879379,38640094783359383319061845263982954216523517627816907447078934796634645568878725873098853451600138293077125185594304859100717837818644,3010979238090566973903397581733790868413205,2967423095124686850580085631982524537346838,8262797686615782008771681047,4716808445224209114040808759540274630458572306828973945369596553896959602741390369194328728756883290910882362355369424647677385496,169927331187402088492354320591496569371480760821908184354951648401384219807672543537399874807539661234616859483945536349119027993,29856964829951874786206165037914908,766338759793895206486339500570418319042212948079287081,40242836246231619887554211526122340,2221512846935236456656227658968276119853931,588838136294762742389086855498894549308990949006306006872416615508997431778160162685730210438421857624639251429210170046126988,196734181878692968323995854476166863757,32454242386272700473289183571712910,20742921001393132898671564421083806429000956907608429491823561281316785392307733553650023454874825908311952626317553748253584,2510022013817169527937209096807706318273016675092191519208172810170132856424363811159330900035647770361596192209425565094230101879512365112212,38268557044347194127878337763307781000263035059716548026006090532832286313632772039611496881182183589612074763325476780475635300670366,313496035959558473909391354319343013381587870183552334376454877546140548196705012036510482851350822793435053089435355673502419978847099815,4671454717478842049482428452922683374368222748949561377754298445038314500152546644792422799934882959315528834406341895950809799595,25077328022062883009959858356424041143887615369266537126893993139244150352409475988266566722380469710257715854064267940764128925448248237,40242836246231324685605844165335982,38268557045999834049853959260687569270344962659287559859401300548335428520994258152115860112943210947193897601093980998272864208657332,21038456249201817301197158428922214052384490399114661157967201992060312512885240842996401139892908519157200871244398121560334497353001843957013445,1742328805364808121148828020663097779821510,319628721052337201043113373324270406900224308203782278198097883727704332546190979007267636277102309053576364400115505615440924813782260680,40891873363220765341764092290702282,39516260439448906958952785689424814104728509743434783276265055245014776740158709437561157769645457163327246377052309062890790624271307,36150237397956027559116848089225306656822151055351494433750968035610254693638257485849034172468646999734596409779255697198623599205327,69691372300930018442830211554256,11403657885233613606169590641555368026068774390265493473577518232739265339573728922579548346757549829159350248876732617556333419441527761,2814966616771087183193542832953711172328402,23417018484317302098922030930371318319526550484,8589247504806682855256202197,2853078241866232291101440788986069212011478,39394261618982092912353703970817904920009990036112249231091052450375250185692991909400435484541246495247810763209219136846963933289431,11449101955737502082500259348093683155330846154260576447976287039688200708947436947856309124813586781411510607828817826545248170124876760,69691375925493147428529279966170,38313243082525698025324901408893797280095195,38313243082525767351176027209803820805757916,1392033864445296095100570564864666975309550401783460111819985996885903634014567832810173956470095549006439832934386645262241833786333,11539962343646340625517695657662024825046103823342114158011441175077970893169987081420213210541566966114759819777204810994952966712171486,11676239052341430263361927486418822500443974702500891758507237404387105058497029583677905992893792027956478447365031059860434986079460319,322717791182703040641946950909713966095198811367600159080297082072746931623638906163977219871130703631148177605470314920963527085830282208,93417811292449749062150836488725721501142777792235883256877697547758551559069970728275185861876786603114235715070905425989019713898580909026,570911791224741243513593725497482212,300185785167950091032436963533543274439952128118819360111168501342254240622714141083417385262979992081363909955026579026677004354979994623]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 702394592167035412524057438427326876289569154799206761241633805256668006325621385798604212865952699601206276827842354216600397068535195676180766052390793155425571773533458234555737901206552579754139635571627857599544952743715226199153908730626443130625534860128834935206401838887749276223250982742736262622559123913339600473564183934392172192063653934152226440493719050173964436814617765156049914209856447307086146781076522377365710941245931832640253167498114643030345863977686980308599688064059022931268573997160862966101223281370229966438977681850436866195957092238802956755048364246632843632546805139444236133277526890352211309163668883531274017006096421113882497236487940228447158970787435740492486227692983562244459341258332389296438313259181862455385247136223428042087186517045575112977723528241573483285613822741497736422427748749237004211492997627958745607706634005392027185720588999653873804610198219988000523534341325623289287115005599856928476485949964440328726822287741276523848043592434139833105213559347782133978364451910609956708031536218519937415185795110204976147303449553075889685208460331905753921376433029222445855089900765310460207239481250452261404153794224969009225486100291541362747896216249680528975290458956789365468930929058554957721581250227429215191184985212028074969813354458310405949977154212540820680352877064409389737709823978179392246592151612972879717098113608070946421325229275822960931142228426182038270612628829501830541697227990425458001209218297950903136163512097356785984286279356361995044030946564605903093665816417659892651803618384414791177174637908221543201329566084264756704778014042061320795988269484770794889123584555447190811894048476047674616215422480280624395039931583119726714719313037828827973029598432868314780257767048115211766403792300777791495100435801879944065464389555885327037704072157307563182854261607411306699765985466793023288295428389036179248301964936588913272495159192315171760434298895548163577801375050285941271921904663656977154760128325676162093989169951657332569714027946940157040950712196182270904608781243945180001922015682441331860658177296457606872423903932028377569592928999401321608687568960077705070412438564943375217478441252538149590660076710277447451069509362954290718946935838225457167569113240891795369297305735036844018592192369744043747378517152782676339118397879888478146003289497782470175560882638949952685178624377907886383659634919214510621304148781944534664623653239479152257258801127705665201395225137148572234130612189210673713651923223560976683388064738644370277936549497114481104065539027687852045903894679967928609752165297469962189323749772805170860941707206727786427970458342561282285319386706790206598363239068333901766310830112579113329694653248879360327388638731576369714934457737502493801306231733300441416351812093517929432056338143496243998967126023737445455431169614237057628199351380968752308872462652648517303261746261633980352062524016078832642076447860935247874401567739429459959458519787054943752778167465424229220429893268161666125379457374150445755566039973326938950823106023433919518493069657089159149612261871875828620885007493038606618245295818062680869970976146108228900006949709262760012283937358641272991586299921460739032345781337265939043791024825781741673667225620383020310119941932192)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4473116772889347240812137179576505339740993501465549192591242111454407476501529549654440841499499139070769527180947650940797819913,11419293827322253826058686424334152168223513610,2749631080396503214793483566998786656705590,20743082420334162448891210910757811862334601780570808136436781111950063039216911840920900540374244704433321223231597355048116,271180036964455537027206124799605349568,24544234936186782108758150679420370435469001510921451060558287642882788234063890105703070676819897596614203064349605813656769,26527402842557527905613896603518683554954215559814294718412234028706005607772824143178638308139043451156976700424675888569538,30493738655299019499325388451715309793924643657599982034120126800352440355190692218129773570777335160242523972574816038395077,4722653366777495269352516043917138959565,169926008843412544705917455737518542266375839594241928708379085798294627678451747929498014252279367963616059662864489313386732750,38268559077094540272142499306560426438182113059515665817438339433738197151646177907193169286898594353183420332119677455567752253250769,4671454717398146740792212559495935900243128627876758071728385210262356395260651406604396512602706542025524527173969921826661440722,38645640124400264870756623589731028654012318101538670913624485771299017018855823236849296632173373929815142805784731884041604694121694,310497809568894427184092389624804920165077715081013504377446483899691726683345461549636432991316525437764089111052368141882213871520947466,38645640123739208901966374990779113345979547061710266171374654862508476166713073121164776465473952570567458732734857659965058960170252,316585083884869721500456081949016376746306161327475616289063916924631034812815009210349969639608933637561568647275655850549515087943671065,39017177862751398093149882491454286562240029629810625540572643147993179872199225670759950317626954143825536465326688103045059418627354,560908521613374739083368433734509972876240851151065125357640203908653787098426008324615966297343886839828522721152933157772572,564544329441721106377603967928690213595297076907368672063705772282663018950225720726654506954762320906490274387290561628445981,1392033864445296095100570564864666975309550400290215348267119057486502874052536905955364641164985680763914109389848398272025008905510,50423664686732885939457368752599036137698493070116776888245557,6269163193202947034441010545462074487483409047973923667595914683272250216458680839126814274023094436014523686723816998630792458895284734578909093182,255323505346155987428882543270844583434324716927585099345680209388795090200998172640550894893455568637375655990421081788738099230342086221230227577375527703318857893904044043378046,36144692058567785929397691260857020489415278181200742800600627076449025451022646234602954223656438720497242268710376802315545669115307,1631361387278065654989524345815368855811864509861469614,11403541420921876975732495867045393973970257641085819130420905002712834539129078100224427790928777683375181462935578272157892166910320065,3529942205567270313658722001010503600118775586686141542284994665834744684243393773944925015328190545825203760014201013283705701319438244344640463236430833027176726573140897897225727]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 46233228493932006506937471016315512428890036550324930729694855554720310310293681682170432905255049002043844523242865664156070801213506912866771607012157466124598947929343629426756635127809352884594023549576058542835700137368233860181002684096872414327958977140495963830203258611978773086867944445143078751166793921306111556340858947492387700446201431135472990431406948152816396881979018014596856634448045977264624737678732583973330353666788061495856384729265718758208125126300243441615962829210268450818713608989887072792240557038262660134121596805827305677139336621062211085827847947544396119686323764341677352388073580727870809488333746104102027535758535522168163885346233893555556916929617303282354639848643463781915481050326550179586428525564910936093885788717663575577637005436429667857808329124922436327315553569987873302831292670861906845761783926271483257615762806353034378786370034557370616731443591533160282328767102585982370017069911236138084027424083718818501301340122776926142598762331403321460750116861408789182077368614643618205716558642103925776979523581426318767775052554854775836958006595705182191642153327731325392676785047346699881927368828217359651917901904489911803875675654091046399462165457364971797202396197152385421907646938605603193385509908954302934780159976759380885319757316411075947596372079639488226260397043511448424664120795660775992768765527196991050593670231434499738423452841951547398674716012727418787211902258646467755119132696024036481864427126067743925107763690262667892484823254233955145198960050756538502527657863788745916569860653117880993430003695516868797548828870014598266992911918513533423927861548474514406937126985618216391607180238924903356799068123889821500024155083604233918672819089723425923964963410505170370430692605441658729544149910672184398503831239133638838600447917272786186873882695951139452073858460399647425535342809717411492344323356268213379070830632943643525210581858227526682819865860300155651648235677159225631530325100180727447608362757050942801232200405871516360088574536767299981978164027251099350334418025573659489947776706692622404764420716840543805779476693645508064659877078936813194214226313531725671614232117844470817003080240846130566514066460708502464870519221795691167428385648156705732996301867042881519483929657493736370779880725958117271358821364450364718616111587368968692358695504797127337144832283865868951992324230477477573325675273337823035921521086003144333068455865480420272638802614661927851898647938201017030696297059401565736212308046702128667766029488272687861210870877372056630128950490528033123567951693647592883951005440823829369606000847497750654878106960271273161157426053238714716997017571882016711683203486107098004790687629342326792692308248372817878403455215383136185769740183104238275490225345307946101113383006243388743605991739022145119912118291992134780512673331113143668137467460628754063146328439844155735779811067884479774656663807734023472251090260081)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1392033864445235566230875797401751898246150872982554660020376486077478722260288475558299993466562013997862793727074825015305250643607,1392033864445235566230875797401751898246171253289025588937770576762484859589457319035121468600127377426965042102972326240487127228056,39022723202800695691659287918774488037679673543789781967847670994262605516717388321582733151403536912436388010475482769810345179586202,4809430484629430243308037847420857828119061452551840200939608397526145400392732596158919035567339360787743591310379751676062047901,20742921001393132898671564421083806429000957041004535127540448427123371793500426843755977405428220770464141461301542145597091,24759336084924153035238614822289574987096157222677934629409794901798899392834061335774778165346814609736683549965392504636291964695846568,4565710882679911611787098069845892727420285600126032331381000689224588105866699047479560170786701640210742756180767083633892761259,20742921001393132898671564421083806429001199889437450766050786374078810814475809349829416960070369444065929577350073390571184,35992595756787143917054992739038982746250931,20742921001393132898671564421083806429001260597840332820084252607263399049441641925043137339430408563203733918108986053336757,1392033864445235566230875797401751898246150873480120752290961691353338051018250842442517944088014384653655937319944249635291158126266,3061197268318223017519275176756421982249233697592854561970008169375318380493268975723490526345342580819412525113291305913986878381756,10000653009450067488450919322270288235181426378082488395886093163433945037559470929337935381005020802757435078,265862476112593792714256332362770259726,329669314529122176416352464889619848982,3072287947094706276957588833492994317062979445894357828270690087697776865724491478215650423969759139131802089957136920201302775013257,20742921001393132898671564421083806429000956907608429491823574446759388310468648847167901945134686262246619013994269080919946,113142956991722022530676872612588604937421784933182285401604423457765522673779310288034927415268803369192357504259234235723029516698091035272209592590250,350926819761237054332641698916715306927,169926008843435940548973653038511406244507284941034991899342183421311260599462900516231141544480219916048007751739416545025171376,4580747261503900356699092222369168989361695038327061603590291462727757912526287756605595099958690293696560420895471994446018617265,37397938760310394239770571003903056946449947723623172242948287131393474765245271941360848931406512842104109749105934748569671586389939,11419337378810406434728347902515226227193421751,20742921001393132898671564421083806429000956981718985438034556370255027469052218022881745256620251982261858449250019769950150,11630811622594155484355411802023826774895660901602617405736147334401451397465097864334657756739648181548601832809918008845638012407750650,1393956766030548554288823757855573336629243,28796494817460344611708988124895920058964753993793921324868429499794373846409767669585057013414235412429192032611892988054353273292295801848743963917287682503450623]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 79962684790094496124171260713957670545580210298266096663895707560008040589224539034925533010276767838364284203459684517411071764425271635800964648605239162483070907117608194656583491741612007927581243004522643797927540859946537783266848339068471731907091903789697039252438812947677155460363525568361223087104944395081502138402079671151282235894159283382914928647163790172677506409798312282603471021075398217515054479356184738887081722862509404973350098834097858984907631291802756872821766377059065755873408575453271463960542329246480782695586121902813428011097154153622262807521717796519161648094202462891421680007883822082409590828124225632531733653641217460328322960160552467458369332972176666426473905027843154426240910086148109168032655503127432615154154867382582673583774461114862669906535217498203536896537080602269971000843528603059493028991540744219038042147769039522638027074327568806825997709850904847454590784544545967371487811310862106636618424038482673094287470840190224041123920123501591136169701324335977673102224406942131360375351772183688651970853009849079649212561209149098726111477293830036941514342041376284234039403933373659041116025569577896603485940342462982246452586241120456156292410648549011454689615564766457865413314992247385029538475911637551467566957278223215495934115540996524953604872610733394489841014398239864462276636736131533182189445813635405706035258553860630476807316157703660727962344936721796095197314090868187876178364827177576806992670274367089679813787559276978000592971999567859418600735523384164238532982863585720583303018774886717593381560668878496628421372459243384217186487369232760193141372677107387240319294379189759258465034131575183917506289203365892068988645208150094781884569991304261840577834796306543607980478162014627945994519992598695557044248677078892014162953964154498002028152487340205391883498036022472924591307650631694579604536832443646121533180866175449321688168753688161709905570231820410300423648659653729769740074441886987085494412205693021601262508986659570725065438722285323701200671463877719170118467706248100261752175402646907302148577276339489202284427173267729628908144420377440671237171680383204619053205681752977270420898534079726186410199579799394374485314032781583245137782319477956304489864392176487521743638927495761761582135338405331952131338004890134624282228597334449860977407932711363533614110711870870107248149247906495225198712124777760958375370912718168612705438292204999184213603655662553924872053278655469227408919312939074903413016512844614559425248286109859537081731408917907339117371150151616809057430024555448937008828151499850358876501909555529445674489735550303621133626755234995615154125800060507443618631080771319527395414461423511525014274613152128355516856677107102800776879564205889699474101456782902342250782739739406350178231786544379544897430950924999787101448914272447522895863731707759886524860544503234771590354880469628886080525017567947070092254525731245753727896420232613922493585548223817811536840980978952774559770090232137118492978091592789976561263844271737980744504)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2532094848802872668294868703745581839477655872510794615701118320473234415831391942921239245467646647379317920613636612202]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 107 s8 8192 (Replay.Compact.unpack 107 8192 15522933738992293651887706807709761760802556701756813933397261462995600084134634460505114085976889278865904927187168780822085239368047552698432881121660064624435303079633203488754521102690603780026335961860425470316046805338967845705201101806845206445967141489657788259802824164182443393741862986172094227545637676630025001151324332392638622246691691007296339739448876206428350690545581601402826490963526006301189351319232668484727644128637611022542891424675205077598194859618037659210612182374522300968028045979017081581033643502404662889231418287038541080973514647248995975043753741956656246474443243096900056)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203544636947913293462730316795612251512541937654285996648 := by
  have h := step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))) 8298
  rw [show get s9 8298 = 3618503004345730155203544636947913293462730316795612251512541937654285996648 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203544636947913293462730316795612251512541937654285996648)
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
    (b32 : f 32 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203544636947913293462730316795612251512541937654285996648 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203544636947913293462730316795612251512541937654285996648 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=12 ∨ z.val=24 ∨ z.val=27 ∨ z.val=30 ∨ z.val=32 ∨ z.val=41 ∨ z.val=45 ∨ z.val=47 ∨ z.val=53 ∨ z.val=58 ∨ z.val=65 ∨ z.val=77 ∨ z.val=96 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=175 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b6,b12,b13,b15,b16,b20,b22,b23,b26,b29,b32,b38,b48,b49,b51,b61,b65,b67,b76,b77,b86,b87,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j16.mpr trivial)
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
