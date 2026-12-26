import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 841863304062557165278745624596)) (.fork (leaf 4588025) (leaf 4211067))) (.fork (.fork (leaf 4522433) (leaf 4309349)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4489617) (leaf 101716973625397)) (.fork (leaf 39729766433) (leaf 4243765))) (.fork (.fork (leaf 138003676356763) (leaf 83022725570691)) (.fork (leaf 466329117457) (leaf 70926889590849))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 119307817394327) (leaf 56007327))) (.fork (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712)) (.fork (leaf 44562194537) (leaf 56628540203047)))) (.fork (.fork (.fork (leaf 4211063) (leaf 4522485)) (.fork (leaf 57842559) (leaf 130303738880045))) (.fork (.fork (leaf 141304224768221) (leaf 25841409253391)) (.fork (leaf 62129454243881) (leaf 52615184480))))) :=
  ⟨⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 42548682827)) (.fork (leaf 68727329300533) (leaf 470490374939))) (.fork (.fork (leaf 97318524526761) (leaf 4210995)) (.fork (leaf 136903762043033) (leaf 107211444477955)))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 69826572574799)) (.fork (leaf 462973264647) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 54516201) (leaf 931005867666333557036501762136)) (.fork (leaf 127005875298439) (leaf 72018749857795))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 125908377247941) (leaf 65427854876711))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473269) (leaf 41206341687)))) (.fork (.fork (.fork (leaf 4538759) (leaf 4292977)) (.fork (leaf 112706183602189) (leaf 57236277))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 59930162339885)) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(monoC true 25 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 689) (leaf 113811198713999)) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 96211495673895) (leaf 66528037642281)) (.fork (leaf 54225993848) (leaf 55794309)))) (.fork (.fork (.fork (leaf 4407735) (leaf 53332555800657)) (.fork (leaf 43219853397) (leaf 772530199529286403885239697432))) (.fork (.fork (leaf 4489677) (leaf 138005018599635)) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 38118957065)) (.fork (leaf 99509627953189) (leaf 4538825))) (.fork (.fork (leaf 120409073868827) (leaf 56728311)) (.fork (leaf 46732801187861) (leaf 4399639)))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 58384713) (leaf 4440491)) (.fork (leaf 53332555800661) (leaf 139105066770555))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 124807926014083)) (.fork (leaf 57731273482311) (leaf 452503003883))) (.fork (.fork (leaf 99516876496949) (leaf 69825498701911)) (.fork (leaf 601) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4506095)) (.fork (leaf 467537224469) (leaf 70926621089857))) (.fork (.fork (leaf 67627146567755) (leaf 460020114175)) (.fork (leaf 69823350956079) (leaf 4506029))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 4538837)) (.fork (leaf 113812943986823) (leaf 62129454227529))) (.fork (.fork (leaf 455724622579) (leaf 1084509830362490931464203583542)) (.fork (leaf 42817151055) (leaf 35737953542185)))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 470893077275)) (.fork (leaf 67626072629275) (leaf 136903762026649))) (.fork (.fork (leaf 107213323526147) (leaf 4243787)) (.fork (leaf 28039358603267) (leaf 129207850852451))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 53, 113, 117] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4563499)) (.fork (leaf 54696447) (leaf 4260137))) (.fork (.fork (leaf 58384681) (leaf 97318390046765)) (.fork (leaf 4374829) (leaf 1158785629363652716748094996564)))) (.fork (.fork (.fork (leaf 4325757) (leaf 4276583)) (.fork (leaf 51809779796) (leaf 56630687899719))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42334217805837) (leaf 42145980485))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 110511187370119)) (.fork (leaf 114912723574861) (leaf 67627952005219))) (.fork (.fork (leaf 57285435) (leaf 4407727)) (.fork (leaf 119311441764505) (leaf 4456857)))) (.fork (.fork (.fork (leaf 56367819) (leaf 124801751244899)) (.fork (leaf 1242968575382764907675556429942) (leaf 100616656707719))) (.fork (.fork (leaf 476933612333) (leaf 96214717030447)) (.fork (leaf 70927023808577) (leaf 1124119076801887445821395845190))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 106115288719541)) (.fork (leaf 43756789853) (leaf 4407775))) (.fork (.fork (leaf 94018647187587) (leaf 53926305)) (.fork (leaf 99513654485029) (leaf 4538779)))) (.fork (.fork (.fork (leaf 48453926946) (leaf 55530505183301)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 4374827) (leaf 4342099)) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 1153833264669805403740172337234) (leaf 4571585))) (.fork (.fork (leaf 4391269) (leaf 49796268086)) (.fork (leaf 55531042021381) (leaf 4506083)))) (.fork (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 4227337) (leaf 40132468775))) (.fork (.fork (leaf 138003407790235) (leaf 109411004637315)) (.fork (leaf 112706183635021) (leaf 4407791))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57056031) (leaf 1163737993836125587323841855574)) (.fork (leaf 70926889525313) (leaf 136901614280873))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 44964896879)) (.fork (leaf 96210421899303) (leaf 4440533)))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 66527500754985)) (.fork (leaf 135805190037703) (leaf 55614063))) (.fork (.fork (leaf 42682916941) (leaf 31339772813353)) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860))))) :=
  ⟨⟨⟨⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 921101138278652443468940214356) (leaf 57465681)) (.fork (leaf 67626206978075) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)) (.fork (leaf 817101480593356629586108497930) (leaf 130307497500845)))) (.fork (.fork (.fork (leaf 56548065) (leaf 1104319288916514748262704726078)) (.fork (leaf 792339658304644129070137147440) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 4276601) (leaf 130303739125805)) (.fork (leaf 1252872095844639916863203786938) (leaf 4292909))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 51407077454)) (.fork (leaf 47834058006599) (leaf 4473317))) (.fork (.fork (leaf 453979579121) (leaf 623)) (.fork (leaf 92918464454791) (leaf 53330676293661)))) (.fork (.fork (.fork (leaf 4358513) (leaf 1064685864255900868649226977326)) (.fork (leaf 62125695672361) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 461496689413) (leaf 106115691372719)) (.fork (leaf 42686259806) (leaf 70927023349823))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 444985893593)) (.fork (leaf 100617059377319) (leaf 58203051))) (.fork (.fork (leaf 96214716899367) (leaf 457201197817)) (.fork (leaf 668530540958528860065840054278) (leaf 4522423)))) (.fork (.fork (.fork (leaf 647) (leaf 55528894341157)) (.fork (leaf 4587981) (leaf 69826975162455))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 136905641205941)) (.fork (leaf 106113677861009) (leaf 57662313))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 575)) (.fork (leaf 4530727) (leaf 4440475))) (.fork (.fork (leaf 464852542219) (leaf 99515801968661)) (.fork (leaf 64328477483107) (leaf 990414902064898750246514917392)))) (.fork (.fork (.fork (leaf 4292907) (leaf 137997233119323)) (.fork (leaf 4243795) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 95115071037453))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 70926889607261) (leaf 117111747322053)) (.fork (leaf 61029808365639) (leaf 50601672770))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4972718)) (.fork (leaf 65424633258023) (leaf 911196409186092210184164016208)))) (.fork (.fork (.fork (leaf 57105189) (leaf 35737416622125)) (.fork (leaf 4407767) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 1208302022488926717672722595944)) (.fork (leaf 56187573) (leaf 138001260109979))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 45636067449)) (.fork (leaf 69823216672815) (leaf 113809185431687))) (.fork (.fork (leaf 58022805) (leaf 4235779)) (.fork (leaf 96214716899371) (leaf 4211071)))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 66527500738601)) (.fork (leaf 53823291506) (leaf 53332690018337))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 69827109511271) (leaf 57613155))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 4432411)) (.fork (leaf 4374813) (leaf 4456905))) (.fork (.fork (leaf 120406926319643) (leaf 464449839883)) (.fork (leaf 4325697) (leaf 129207986053219)))) (.fork (.fork (.fork (leaf 448207512287) (leaf 137997098901619)) (.fork (leaf 58384693) (leaf 130303739076653))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 70927023825015)) (.fork (leaf 52212482138) (leaf 56630687948871))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 631) (leaf 110511187435657)) (.fork (leaf 437334549187) (leaf 121509793800269))) (.fork (.fork (leaf 68727597867061) (leaf 4506031)) (.fork (leaf 76425118900227) (leaf 18143888236565)))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 138004481728715) (leaf 4538777))) (.fork (.fork (leaf 124801482776611) (leaf 931005867408065628105368862776)) (.fork (leaf 100617059360903) (leaf 58399683))))) :=
  ⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 53332287348809)) (.fork (leaf 747768376060085868192602570766) (leaf 70927023611969))) (.fork (.fork (leaf 85214097530891) (leaf 119307280507029)) (.fork (leaf 136901614297269) (leaf 655)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 56628540153895)) (.fork (leaf 926053502972490749277473783862) (leaf 4211023))) (.fork (.fork (leaf 473577759523) (leaf 99517816021045)) (.fork (leaf 583) (leaf 101716972740661))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 43, 27, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4538827) (leaf 56908557)) (.fork (leaf 4424129) (leaf 48856629288))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 64327403610181) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4424105) (leaf 58384761)) (.fork (leaf 4555177) (leaf 140204713140347))) (.fork (.fork (leaf 4243835) (leaf 4555201)) (.fork (leaf 55530505150469) (leaf 4473315))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 58] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 593) (leaf 4276533))) (.fork (.fork (leaf 138003407855771) (leaf 91818818592899)) (.fork (leaf 1223161534459014884902752075886) (leaf 4432411)))) (.fork (.fork (.fork (leaf 70926889525345) (leaf 16079778123998781467)) (.fork (leaf 101716973658265) (leaf 665))) (.fork (.fork (leaf 35738356211759) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 52883652708) (leaf 455456154355)) (.fork (leaf 635) (leaf 35737953558581))) (.fork (.fork (leaf 68727329169461) (leaf 57449295)) (.fork (leaf 106114751783085) (leaf 4243763)))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767)) (.fork (leaf 56531679) (leaf 1104319288879598739917588643902))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))))) :=
  ⟨⟨⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 55401045)) (.fork (leaf 4522421) (leaf 615))) (.fork (.fork (leaf 114912724033613) (leaf 4309361)) (.fork (leaf 35737416605737) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 53331750395977) (leaf 135805189939383))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 141304358985975) (leaf 4325759))) (.fork (.fork (leaf 127008023044231) (leaf 62129453998121)) (.fork (leaf 54494462076) (leaf 457066963705)))) (.fork (.fork (.fork (leaf 4456887) (leaf 645)) (.fork (leaf 29140078370853) (leaf 4506061))) (.fork (.fork (leaf 66528440279095) (leaf 827006209981051255601953816590)) (.fork (leaf 138005018599603) (leaf 57645927))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [107, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173))) (.fork (.fork (leaf 4587977) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 46732801122309)))) (.fork (.fork (.fork (leaf 54876693) (leaf 4210987)) (.fork (leaf 137997233119347) (leaf 58384717))) (.fork (.fork (leaf 4489643) (leaf 140204578857083)) (.fork (leaf 70926889607285) (leaf 124808194449539))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 98416693764227)) (.fork (leaf 55253571) (leaf 4342025))) (.fork (.fork (leaf 40669405231) (leaf 965653078595662189055595044870)) (.fork (leaf 911196408632676376074215096368) (leaf 57088803)))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 67627146567723)) (.fork (leaf 56171187) (leaf 138001394393243))) (.fork (.fork (leaf 4260193) (leaf 45501833335)) (.fork (leaf 443509318355) (leaf 58006419))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 4 (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4440573)) (.fork (leaf 4587989) (leaf 69827243532351))) (.fork (.fork (leaf 62129454227497) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 1138976170883411369896697167948)))) (.fork (.fork (.fork (leaf 4530727) (leaf 106114751766673)) (.fork (leaf 53332555767885) (leaf 136904835801289))) (.fork (.fork (leaf 16480616639220310139) (leaf 45631544647683)) (.fork (leaf 4407743) (leaf 46843117578))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 448073278175)) (.fork (leaf 4276521) (leaf 114912724066449))) (.fork (.fork (leaf 58384685) (leaf 1158785629363639204299945443412)) (.fork (leaf 51944013910) (leaf 131407277777123)))) (.fork (.fork (.fork (leaf 454248047345) (leaf 629)) (.fork (leaf 4210999) (leaf 110512261111943))) (.fork (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892)) (.fork (leaf 4456879) (leaf 138004616012003))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 21 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 461765157637)) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888)) (.fork (leaf 62128917192777) (leaf 4407799)))) (.fork (.fork (.fork (leaf 58383297) (leaf 105015105904687)) (.fork (leaf 70927023743073) (leaf 55958169))) (.fork (.fork (leaf 4210959) (leaf 101717107974313)) (.fork (leaf 53332287299617) (leaf 653))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 56628003282983)) (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670))) (.fork (.fork (leaf 103915996995637) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 131407143362735)))) (.fork (.fork (.fork (leaf 56892171) (leaf 1109271653573455062324326301760)) (.fork (leaf 42336097181701) (leaf 129207851311203))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 55056939)) (.fork (leaf 95111044505643) (leaf 137996964552795))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4596271) (leaf 61029942616163)))) (.fork (.fork (.fork (leaf 4571537) (leaf 103915996749877)) (.fork (leaf 599) (leaf 91819355463811))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 53332287332425)) (.fork (leaf 4210991) (leaf 70926889394241))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 67627280851043) (leaf 119309428007063)) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 671)) (.fork (leaf 69823350956087) (leaf 473980461859)))) (.fork (.fork (.fork (leaf 4440493) (leaf 34637770743823)) (.fork (leaf 4473301) (leaf 69827243728959))) (.fork (.fork (leaf 57731273269289) (leaf 455590388467)) (.fork (leaf 1084509830362490931463398277174) (leaf 5218380))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 470758843163)) (.fork (leaf 106114751766697) (leaf 67626341195803))) (.fork (.fork (leaf 136903762026697) (leaf 4227357)) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503)))) (.fork (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 54680061)) (.fork (leaf 4301323) (leaf 58384669))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 4268551)) (.fork (leaf 4211047) (leaf 56630151028807))) (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 24740957888517) (leaf 41877512257)))) (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 110510650499207)) (.fork (leaf 4391281) (leaf 57269049))) (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 851768033450220264447797690392)) (.fork (leaf 141304224751809) (leaf 812149115899509319876720771140))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 50 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 56351433)) (.fork (leaf 5218911) (leaf 62128917192781))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 141304358985919) (leaf 70927023808625)))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 55827081)) (.fork (leaf 4555191) (leaf 43488321625))) (.fork (.fork (leaf 4325689) (leaf 85221614641283)) (.fork (leaf 69826975162423) (leaf 136905641074869))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 38655893521) (leaf 1168690358751333830316596461656))) (.fork (.fork (leaf 4489627) (leaf 1109271653573446052925511303232)) (.fork (leaf 48185458718) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 4571563) (leaf 140204578398331)) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 61029808365607) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 14844413698051))))) :=
  ⟨⟨⟨⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 139103053717709)) (.fork (leaf 4473223) (leaf 53002939))) (.fork (.fork (leaf 4227441) (leaf 467805692693)) (.fork (leaf 66526963769417) (leaf 141304358969537)))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))) (.fork (.fork (leaf 138001260044443) (leaf 4342113)) (.fork (leaf 681) (leaf 62128917192783))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 475322802985) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283))) (.fork (.fork (leaf 66524279119913) (leaf 53746059)) (.fork (leaf 54428711542787) (leaf 4424141)))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 68725987057741)) (.fork (leaf 4555265) (leaf 99513654485043))) (.fork (.fork (leaf 136903761928345) (leaf 4473289)) (.fork (leaf 56711925) (leaf 4358465))))) :=
  ⟨⟨⟨⟨(incC true 29 59 10 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 133606032564323) (leaf 4374825)) (.fork (leaf 137997098901611) (leaf 58384695))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343)) (.fork (leaf 128108608643239) (leaf 100615582834823)))) (.fork (.fork (.fork (leaf 105015642742935) (leaf 42414448713)) (.fork (leaf 110512261177481) (leaf 130305886822477))) (.fork (.fork (leaf 66528306044981) (leaf 4243789)) (.fork (leaf 757673105447744466510940487698) (leaf 136903762043081))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 80823165411331) (leaf 62129856897103)) (.fork (leaf 16512158879041675419) (leaf 4276553))) (.fork (.fork (leaf 138004481728683) (leaf 4571545)) (.fork (leaf 56498907) (leaf 124802288148579)))) (.fork (.fork (.fork (leaf 54483429) (leaf 114912858316945)) (.fork (leaf 931005867666333557036501631032) (leaf 478410187567))) (.fork (.fork (leaf 37933755179011) (leaf 66526963769431)) (.fork (leaf 70926889590897) (leaf 4407751))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 57826173) (leaf 134702322573365)) (.fork (leaf 134702322065461) (leaf 4587993)))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 466194883345)) (.fork (leaf 4456897) (leaf 4243813))) (.fork (.fork (leaf 55530236715013) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 451160662759))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 70925010083873) (leaf 1138976170883411369896294056012)) (.fork (leaf 64328208916533) (leaf 470624609051)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 1267728283084220669928156954752)) (.fork (leaf 4276531) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 463107498759))))) :=
  ⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1104319288916514748262167855166) (leaf 4260217)) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 4243757) (leaf 886434585716887172541300916262)) (.fork (leaf 4440549) (leaf 55417431)))) (.fork (.fork (.fork (leaf 4555189) (leaf 41743278143)) (.fork (leaf 84122371432583) (leaf 53188935))) (.fork (.fork (leaf 53328528777233) (leaf 4334095)) (.fork (leaf 57252663) (leaf 4587991))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 120406925860891) (leaf 16512123694669062235)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 124801751228515) (leaf 5014111)) (.fork (leaf 54319569) (leaf 62127843418185)))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 141304358985967) (leaf 54628696190))) (.fork (.fork (leaf 55810695) (leaf 4473271)) (.fork (leaf 43354087511) (leaf 1183547452611514839356069363806))))) :=
  ⟨⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),(incC true 30 61 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 4538829)) (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021))) (.fork (.fork (leaf 472235418401) (leaf 51132995575837)) (.fork (leaf 38521659407) (leaf 99513654517813)))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 112705109844037)) (.fork (leaf 4407707) (leaf 59930430972003))) (.fork (.fork (leaf 133606166782051) (leaf 114909770817673)) (.fork (leaf 54893079) (leaf 137997233119339))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 58384719)) (.fork (leaf 4506027) (leaf 4243797))) (.fork (.fork (leaf 140204578791547) (leaf 4473299)) (.fork (leaf 70926889607277) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 50467438656) (leaf 116008879808643))) (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 69825498701903) (leaf 4972590))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 911196409186092210184164016176)) (.fork (leaf 4588015) (leaf 467671458581))) (.fork (.fork (leaf 26941189365801) (leaf 70926084087873)) (.fork (leaf 62129722662957) (leaf 460154348287)))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 679)) (.fork (leaf 96216999387271) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 62127843434569) (leaf 136905775440055)) (.fork (leaf 4571565) (leaf 4465183))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 96210421899279) (leaf 945862961526514563876414799934)) (.fork (leaf 118210990497927) (leaf 66527500738633))) (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012)) (.fork (leaf 68725987057749) (leaf 4342045))) (.fork (.fork (leaf 16476112489837125755) (leaf 56695539)) (.fork (leaf 127008962797667) (leaf 4309289))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 137997233135739) (leaf 58384687)) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))) (.fork (.fork (leaf 135805324288227) (leaf 42280214599)) (.fork (leaf 4440541) (leaf 92919001391241)))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 4489647)) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 127004935774343)) (.fork (leaf 478275953455) (leaf 7147429601283))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(endC h 22 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 85214097530899)) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (.fork (leaf 43891023967) (leaf 441898509007)) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787)))) (.fork (.fork (.fork (leaf 39058595863) (leaf 762606125262424593148619816980)) (.fork (leaf 78624276406403) (leaf 466060649233))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 55531042054213) (leaf 133605898084451))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 451026428647)) (.fork (leaf 95110776053797) (leaf 4473337))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)) (.fork (leaf 4407723) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 4358523)) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 4588003) (leaf 85222151577731)) (.fork (leaf 55237185) (leaf 4276489))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53332690001999) (leaf 40266702889)) (.fork (leaf 4374837) (leaf 109411541508227))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 4489711)) (.fork (leaf 57072417) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 70926621089889)) (.fork (leaf 136904835670185) (leaf 88520954912905))) (.fork (.fork (leaf 56154801) (leaf 443375084243)) (.fork (leaf 1143928535577249675704961974350) (leaf 62127843434573))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 6 (by decide)),(incC true 8 16 3 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57990033) (leaf 4489645)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))) (.fork (.fork (leaf 66528037642341) (leaf 53286355050)) (.fork (leaf 118209782145159) (leaf 55630449)))) (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 66524279136309)) (.fork (leaf 4243829) (leaf 97318390276241))) (.fork (.fork (leaf 67626072694811) (leaf 1267728283084220674327277469824)) (.fork (leaf 119311307448473) (leaf 4243741))))) :=
  ⟨⟨⟨⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 14844950634499)) (.fork (leaf 127008827564131) (leaf 447939044063))) (.fork (.fork (leaf 4227369) (leaf 4325753)) (.fork (leaf 4440571) (leaf 114912724066501)))) (.fork (.fork (.fork (leaf 4555237) (leaf 454113813233)) (.fork (leaf 42334217674757) (leaf 625))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 92919001325703)) (.fork (leaf 130306155323469) (leaf 67627817787491))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 136903762043093)) (.fork (leaf 128107668906181) (leaf 4424089))) (.fork (.fork (leaf 461630923525) (leaf 445120127705)) (.fork (leaf 58219437) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 457335431929)) (.fork (leaf 4571575) (leaf 649))) (.fork (.fork (leaf 4374841) (leaf 85221748859011)) (.fork (leaf 30239724216359) (leaf 827006209981051255601953849414))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 7 (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 577)) (.fork (leaf 4563499) (leaf 4407755))) (.fork (.fork (leaf 70926084202601) (leaf 4522395)) (.fork (leaf 56875785) (leaf 46734412161093)))) (.fork (.fork (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)) (.fork (leaf 138005018534011) (leaf 97318389293101))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 65427854876743)) (.fork (leaf 4440501) (leaf 69825364418639))) (.fork (.fork (leaf 4260209) (leaf 112707257475149)) (.fork (leaf 1064700371882249584611597336622) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 1208304440598833875863278780520)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605))) (.fork (.fork (leaf 4366867) (leaf 46173003905)) (.fork (leaf 124806046703747) (leaf 58039191))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 643)) (.fork (leaf 54429248413699) (leaf 4440525))) (.fork (.fork (leaf 69827109511223) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 53332555702301)))) (.fork (.fork (.fork (leaf 4465183) (leaf 4506057)) (.fork (leaf 120406926254107) (leaf 464584073995))) (.fork (.fork (leaf 29139004465157) (leaf 4571583)) (.fork (leaf 47380054034) (leaf 4374849))))) :=
  ⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 125909316690019) (leaf 737863646672391243276268879882)) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 58384705) (leaf 130304812884013)) (.fork (leaf 34637770743847) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 70927023824991) (leaf 62129454243913)) (.fork (leaf 118207768879239) (leaf 633))) (.fork (.fork (leaf 4538845) (leaf 110512261243017)) (.fork (leaf 112713163448397) (leaf 66528305913909))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 57432909) (leaf 4276569)) (.fork (leaf 99517815234611) (leaf 119311441666201))) (.fork (.fork (leaf 89619258433539) (leaf 51129505521691)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)))) (.fork (.fork (.fork (leaf 56515293) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527))) (.fork (.fork (leaf 7129) (leaf 70926889590881)) (.fork (leaf 85218258296859) (leaf 48933166964745))))) :=
  ⟨⟨⟨⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 21 6 (by decide)),(monoC true 10 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 106115288703129)) (.fork (leaf 871577492225609516479219892256) (leaf 473711993635))) (.fork (.fork (leaf 103916265447477) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 49259331630)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (leaf 841863304062557165278745624596)) (.fork (leaf 4588025) (leaf 4211067))) (.fork (.fork (leaf 4522433) (leaf 4309349)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4489617) (leaf 101716973625397)) (.fork (leaf 39729766433) (leaf 4243765))) (.fork (.fork (leaf 138003676356763) (leaf 83022725570691)) (.fork (leaf 466329117457) (leaf 70926889590849))))) (.fork (.fork (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 119307817394327) (leaf 56007327))) (.fork (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712)) (.fork (leaf 44562194537) (leaf 56628540203047)))) (.fork (.fork (.fork (leaf 4211063) (leaf 4522485)) (.fork (leaf 57842559) (leaf 130303738880045))) (.fork (.fork (leaf 141304224768221) (leaf 25841409253391)) (.fork (leaf 62129454243881) (leaf 52615184480)))))) (.fork (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 42548682827)) (.fork (leaf 68727329300533) (leaf 470490374939))) (.fork (.fork (leaf 97318524526761) (leaf 4210995)) (.fork (leaf 136903762043033) (leaf 107211444477955)))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 69826572574799)) (.fork (leaf 462973264647) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 54516201) (leaf 931005867666333557036501762136)) (.fork (leaf 127005875298439) (leaf 72018749857795))))) (.fork (.fork (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 125908377247941) (leaf 65427854876711))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 4473269) (leaf 41206341687)))) (.fork (.fork (.fork (leaf 4538759) (leaf 4292977)) (.fork (leaf 112706183602189) (leaf 57236277))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 59930162339885)) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 689) (leaf 113811198713999)) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 96211495673895) (leaf 66528037642281)) (.fork (leaf 54225993848) (leaf 55794309)))) (.fork (.fork (.fork (leaf 4407735) (leaf 53332555800657)) (.fork (leaf 43219853397) (leaf 772530199529286403885239697432))) (.fork (.fork (leaf 4489677) (leaf 138005018599635)) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506))))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 38118957065)) (.fork (leaf 99509627953189) (leaf 4538825))) (.fork (.fork (leaf 120409073868827) (leaf 56728311)) (.fork (leaf 46732801187861) (leaf 4399639)))) (.fork (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 1247920940039696207939779362936))) (.fork (.fork (leaf 58384713) (leaf 4440491)) (.fork (leaf 53332555800661) (leaf 139105066770555)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 124807926014083)) (.fork (leaf 57731273482311) (leaf 452503003883))) (.fork (.fork (leaf 99516876496949) (leaf 69825498701911)) (.fork (leaf 601) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4506095)) (.fork (leaf 467537224469) (leaf 70926621089857))) (.fork (.fork (leaf 67627146567755) (leaf 460020114175)) (.fork (leaf 69823350956079) (leaf 4506029))))) (.fork (.fork (.fork (.fork (leaf 96211495673899) (leaf 4538837)) (.fork (leaf 113812943986823) (leaf 62129454227529))) (.fork (.fork (leaf 455724622579) (leaf 1084509830362490931464203583542)) (.fork (leaf 42817151055) (leaf 35737953542185)))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 470893077275)) (.fork (leaf 67626072629275) (leaf 136903762026649))) (.fork (.fork (leaf 107213323526147) (leaf 4243787)) (.fork (leaf 28039358603267) (leaf 129207850852451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4563499)) (.fork (leaf 54696447) (leaf 4260137))) (.fork (.fork (leaf 58384681) (leaf 97318390046765)) (.fork (leaf 4374829) (leaf 1158785629363652716748094996564)))) (.fork (.fork (.fork (leaf 4325757) (leaf 4276583)) (.fork (leaf 51809779796) (leaf 56630687899719))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42334217805837) (leaf 42145980485))))) (.fork (.fork (.fork (.fork (leaf 767577832769376733023948816406) (leaf 110511187370119)) (.fork (leaf 114912723574861) (leaf 67627952005219))) (.fork (.fork (leaf 57285435) (leaf 4407727)) (.fork (leaf 119311441764505) (leaf 4456857)))) (.fork (.fork (.fork (leaf 56367819) (leaf 124801751244899)) (.fork (leaf 1242968575382764907675556429942) (leaf 100616656707719))) (.fork (.fork (leaf 476933612333) (leaf 96214717030447)) (.fork (leaf 70927023808577) (leaf 1124119076801887445821395845190)))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 106115288719541)) (.fork (leaf 43756789853) (leaf 4407775))) (.fork (.fork (leaf 94018647187587) (leaf 53926305)) (.fork (leaf 99513654485029) (leaf 4538779)))) (.fork (.fork (.fork (leaf 48453926946) (leaf 55530505183301)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))) (.fork (.fork (leaf 4374827) (leaf 4342099)) (.fork (leaf 1049843277505555235159850156072) (leaf 58384741))))) (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 1153833264669805403740172337234) (leaf 4571585))) (.fork (.fork (leaf 4391269) (leaf 49796268086)) (.fork (leaf 55531042021381) (leaf 4506083)))) (.fork (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 4227337) (leaf 40132468775))) (.fork (.fork (leaf 138003407790235) (leaf 109411004637315)) (.fork (leaf 112706183635021) (leaf 4407791))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57056031) (leaf 1163737993836125587323841855574)) (.fork (leaf 70926889525313) (leaf 136901614280873))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 44964896879)) (.fork (leaf 96210421899303) (leaf 4440533)))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 66527500754985)) (.fork (leaf 135805190037703) (leaf 55614063))) (.fork (.fork (leaf 42682916941) (leaf 31339772813353)) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860))))) (.fork (.fork (.fork (.fork (leaf 921101138278652443468940214356) (leaf 57465681)) (.fork (leaf 67626206978075) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819)) (.fork (leaf 817101480593356629586108497930) (leaf 130307497500845)))) (.fork (.fork (.fork (leaf 56548065) (leaf 1104319288916514748262704726078)) (.fork (leaf 792339658304644129070137147440) (leaf 732911281978543932467369525284))) (.fork (.fork (leaf 4276601) (leaf 130303739125805)) (.fork (leaf 1252872095844639916863203786938) (leaf 4292909)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 51407077454)) (.fork (leaf 47834058006599) (leaf 4473317))) (.fork (.fork (leaf 453979579121) (leaf 623)) (.fork (leaf 92918464454791) (leaf 53330676293661)))) (.fork (.fork (.fork (leaf 4358513) (leaf 1064685864255900868649226977326)) (.fork (leaf 62125695672361) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 461496689413) (leaf 106115691372719)) (.fork (leaf 42686259806) (leaf 70927023349823))))) (.fork (.fork (.fork (.fork (leaf 113811198697607) (leaf 444985893593)) (.fork (leaf 100617059377319) (leaf 58203051))) (.fork (.fork (leaf 96214716899367) (leaf 457201197817)) (.fork (leaf 668530540958528860065840054278) (leaf 4522423)))) (.fork (.fork (.fork (leaf 647) (leaf 55528894341157)) (.fork (leaf 4587981) (leaf 69826975162455))) (.fork (.fork (leaf 827006209980988204657079271438) (leaf 136905641205941)) (.fork (leaf 106113677861009) (leaf 57662313))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 575)) (.fork (leaf 4530727) (leaf 4440475))) (.fork (.fork (leaf 464852542219) (leaf 99515801968661)) (.fork (leaf 64328477483107) (leaf 990414902064898750246514917392)))) (.fork (.fork (.fork (leaf 4292907) (leaf 137997233119323)) (.fork (leaf 4243795) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 95115071037453))))) (.fork (.fork (.fork (.fork (leaf 70926889607261) (leaf 117111747322053)) (.fork (leaf 61029808365639) (leaf 50601672770))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4972718)) (.fork (leaf 65424633258023) (leaf 911196409186092210184164016208)))) (.fork (.fork (.fork (leaf 57105189) (leaf 35737416622125)) (.fork (leaf 4407767) (leaf 68727060930605))) (.fork (.fork (leaf 15940171481205268579) (leaf 1208302022488926717672722595944)) (.fork (leaf 56187573) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 45636067449)) (.fork (leaf 69823216672815) (leaf 113809185431687))) (.fork (.fork (leaf 58022805) (leaf 4235779)) (.fork (leaf 96214716899371) (leaf 4211071)))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 66527500738601)) (.fork (leaf 53823291506) (leaf 53332690018337))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 69827109511271) (leaf 57613155))))) (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 4432411)) (.fork (leaf 4374813) (leaf 4456905))) (.fork (.fork (leaf 120406926319643) (leaf 464449839883)) (.fork (leaf 4325697) (leaf 129207986053219)))) (.fork (.fork (.fork (leaf 448207512287) (leaf 137997098901619)) (.fork (leaf 58384693) (leaf 130303739076653))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 70927023825015)) (.fork (leaf 52212482138) (leaf 56630687948871))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 631) (leaf 110511187435657)) (.fork (leaf 437334549187) (leaf 121509793800269))) (.fork (.fork (leaf 68727597867061) (leaf 4506031)) (.fork (leaf 76425118900227) (leaf 18143888236565)))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 138004481728715) (leaf 4538777))) (.fork (.fork (leaf 124801482776611) (leaf 931005867408065628105368862776)) (.fork (leaf 100617059360903) (leaf 58399683))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 53332287348809)) (.fork (leaf 747768376060085868192602570766) (leaf 70927023611969))) (.fork (.fork (leaf 85214097530891) (leaf 119307280507029)) (.fork (leaf 136901614297269) (leaf 655)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 56628540153895)) (.fork (leaf 926053502972490749277473783862) (leaf 4211023))) (.fork (.fork (leaf 473577759523) (leaf 99517816021045)) (.fork (leaf 583) (leaf 101716972740661)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538827) (leaf 56908557)) (.fork (leaf 4424129) (leaf 48856629288))) (.fork (.fork (leaf 55073325) (leaf 935920755438411884356153589818)) (.fork (leaf 64327403610181) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4424105) (leaf 58384761)) (.fork (leaf 4555177) (leaf 140204713140347))) (.fork (.fork (leaf 4243835) (leaf 4555201)) (.fork (leaf 55530505150469) (leaf 4473315))))) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 593) (leaf 4276533))) (.fork (.fork (leaf 138003407855771) (leaf 91818818592899)) (.fork (leaf 1223161534459014884902752075886) (leaf 4432411)))) (.fork (.fork (.fork (leaf 70926889525345) (leaf 16079778123998781467)) (.fork (leaf 101716973658265) (leaf 665))) (.fork (.fork (leaf 35738356211759) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 66527500755017)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52883652708) (leaf 455456154355)) (.fork (leaf 635) (leaf 35737953558581))) (.fork (.fork (leaf 68727329169461) (leaf 57449295)) (.fork (leaf 106114751783085) (leaf 4243763)))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767)) (.fork (leaf 56531679) (leaf 1104319288879598739917588643902))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 72019286728707)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 55401045)) (.fork (leaf 4522421) (leaf 615))) (.fork (.fork (leaf 114912724033613) (leaf 4309361)) (.fork (leaf 35737416605737) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 53331750395977) (leaf 135805189939383)))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 141304358985975) (leaf 4325759))) (.fork (.fork (leaf 127008023044231) (leaf 62129453998121)) (.fork (leaf 54494462076) (leaf 457066963705)))) (.fork (.fork (.fork (leaf 4456887) (leaf 645)) (.fork (leaf 29140078370853) (leaf 4506061))) (.fork (.fork (leaf 66528440279095) (leaf 827006209981051255601953816590)) (.fork (leaf 138005018599603) (leaf 57645927))))) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 68725718556749)) (.fork (leaf 569) (leaf 99509627953173))) (.fork (.fork (leaf 4587977) (leaf 1015176725534081272640691126410)) (.fork (leaf 464718308107) (leaf 46732801122309)))) (.fork (.fork (.fork (leaf 54876693) (leaf 4210987)) (.fork (leaf 137997233119347) (leaf 58384717))) (.fork (.fork (leaf 4489643) (leaf 140204578857083)) (.fork (leaf 70926889607285) (leaf 124808194449539))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 98416693764227)) (.fork (leaf 55253571) (leaf 4342025))) (.fork (.fork (leaf 40669405231) (leaf 965653078595662189055595044870)) (.fork (leaf 911196408632676376074215096368) (leaf 57088803)))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 67627146567723)) (.fork (leaf 56171187) (leaf 138001394393243))) (.fork (.fork (leaf 4260193) (leaf 45501833335)) (.fork (leaf 443509318355) (leaf 58006419))))) (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4440573)) (.fork (leaf 4587989) (leaf 69827243532351))) (.fork (.fork (leaf 62129454227497) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 1138976170883411369896697167948)))) (.fork (.fork (.fork (leaf 4530727) (leaf 106114751766673)) (.fork (leaf 53332555767885) (leaf 136904835801289))) (.fork (.fork (leaf 16480616639220310139) (leaf 45631544647683)) (.fork (leaf 4407743) (leaf 46843117578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 448073278175)) (.fork (leaf 4276521) (leaf 114912724066449))) (.fork (.fork (leaf 58384685) (leaf 1158785629363639204299945443412)) (.fork (leaf 51944013910) (leaf 131407277777123)))) (.fork (.fork (.fork (leaf 454248047345) (leaf 629)) (.fork (leaf 4210999) (leaf 110512261111943))) (.fork (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892)) (.fork (leaf 4456879) (leaf 138004616012003))))) (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 461765157637)) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888)) (.fork (leaf 62128917192777) (leaf 4407799)))) (.fork (.fork (.fork (leaf 58383297) (leaf 105015105904687)) (.fork (leaf 70927023743073) (leaf 55958169))) (.fork (.fork (leaf 4210959) (leaf 101717107974313)) (.fork (leaf 53332287299617) (leaf 653)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 56628003282983)) (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670))) (.fork (.fork (leaf 103915996995637) (leaf 99513654485013)) (.fork (leaf 4596271) (leaf 131407143362735)))) (.fork (.fork (.fork (leaf 56892171) (leaf 1109271653573455062324326301760)) (.fork (leaf 42336097181701) (leaf 129207851311203))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 55056939)) (.fork (leaf 95111044505643) (leaf 137996964552795))))) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 1054795642494563965795006758954) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4596271) (leaf 61029942616163)))) (.fork (.fork (.fork (leaf 4571537) (leaf 103915996749877)) (.fork (leaf 599) (leaf 91819355463811))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 53332287332425)) (.fork (leaf 4210991) (leaf 70926889394241)))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627280851043) (leaf 119309428007063)) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 671)) (.fork (leaf 69823350956087) (leaf 473980461859)))) (.fork (.fork (.fork (leaf 4440493) (leaf 34637770743823)) (.fork (leaf 4473301) (leaf 69827243728959))) (.fork (.fork (leaf 57731273269289) (leaf 455590388467)) (.fork (leaf 1084509830362490931463398277174) (leaf 5218380))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 470758843163)) (.fork (leaf 106114751766697) (leaf 67626341195803))) (.fork (.fork (leaf 136903762026697) (leaf 4227357)) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503)))) (.fork (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 792339655980340863884071403552) (leaf 54680061)) (.fork (leaf 4301323) (leaf 58384669))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309293) (leaf 4268551)) (.fork (leaf 4211047) (leaf 56630151028807))) (.fork (.fork (leaf 4506085) (leaf 55433817)) (.fork (leaf 24740957888517) (leaf 41877512257)))) (.fork (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 110510650499207)) (.fork (leaf 4391281) (leaf 57269049))) (.fork (.fork (leaf 1064700371882249584611865968782) (leaf 851768033450220264447797690392)) (.fork (leaf 141304224751809) (leaf 812149115899509319876720771140))))) (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 56351433)) (.fork (leaf 5218911) (leaf 62128917192781))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 141304358985919) (leaf 70927023808625)))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 55827081)) (.fork (leaf 4555191) (leaf 43488321625))) (.fork (.fork (leaf 4325689) (leaf 85221614641283)) (.fork (leaf 69826975162423) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 38655893521) (leaf 1168690358751333830316596461656))) (.fork (.fork (leaf 4489627) (leaf 1109271653573446052925511303232)) (.fork (leaf 48185458718) (leaf 1247920940039705221737177612408)))) (.fork (.fork (.fork (leaf 4571563) (leaf 140204578398331)) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 61029808365607) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 14844413698051))))) (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 139103053717709)) (.fork (leaf 4473223) (leaf 53002939))) (.fork (.fork (leaf 4227441) (leaf 467805692693)) (.fork (leaf 66526963769417) (leaf 141304358969537)))) (.fork (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))) (.fork (.fork (leaf 138001260044443) (leaf 4342113)) (.fork (leaf 681) (leaf 62128917192783)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 475322802985) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283))) (.fork (.fork (leaf 66524279119913) (leaf 53746059)) (.fork (leaf 54428711542787) (leaf 4424141)))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 68725987057741)) (.fork (leaf 4555265) (leaf 99513654485043))) (.fork (.fork (leaf 136903761928345) (leaf 4473289)) (.fork (leaf 56711925) (leaf 4358465))))) (.fork (.fork (.fork (.fork (leaf 133606032564323) (leaf 4374825)) (.fork (leaf 137997098901611) (leaf 58384695))) (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343)) (.fork (leaf 128108608643239) (leaf 100615582834823)))) (.fork (.fork (.fork (leaf 105015642742935) (leaf 42414448713)) (.fork (leaf 110512261177481) (leaf 130305886822477))) (.fork (.fork (leaf 66528306044981) (leaf 4243789)) (.fork (leaf 757673105447744466510940487698) (leaf 136903762043081)))))) (.fork (.fork (.fork (.fork (.fork (leaf 80823165411331) (leaf 62129856897103)) (.fork (leaf 16512158879041675419) (leaf 4276553))) (.fork (.fork (leaf 138004481728683) (leaf 4571545)) (.fork (leaf 56498907) (leaf 124802288148579)))) (.fork (.fork (.fork (leaf 54483429) (leaf 114912858316945)) (.fork (leaf 931005867666333557036501631032) (leaf 478410187567))) (.fork (.fork (leaf 37933755179011) (leaf 66526963769431)) (.fork (leaf 70926889590897) (leaf 4407751))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 57826173) (leaf 134702322573365)) (.fork (leaf 134702322065461) (leaf 4587993)))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 466194883345)) (.fork (leaf 4456897) (leaf 4243813))) (.fork (.fork (leaf 55530236715013) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 451160662759))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 70925010083873) (leaf 1138976170883411369896294056012)) (.fork (leaf 64328208916533) (leaf 470624609051)))) (.fork (.fork (.fork (leaf 97318524526737) (leaf 1267728283084220669928156954752)) (.fork (leaf 4276531) (leaf 1129071441200555326253214793800))) (.fork (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706)) (.fork (leaf 139104127590573) (leaf 463107498759))))) (.fork (.fork (.fork (.fork (leaf 1104319288916514748262167855166) (leaf 4260217)) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 4243757) (leaf 886434585716887172541300916262)) (.fork (leaf 4440549) (leaf 55417431)))) (.fork (.fork (.fork (leaf 4555189) (leaf 41743278143)) (.fork (leaf 84122371432583) (leaf 53188935))) (.fork (.fork (leaf 53328528777233) (leaf 4334095)) (.fork (leaf 57252663) (leaf 4587991)))))) (.fork (.fork (.fork (.fork (.fork (leaf 120406925860891) (leaf 16512123694669062235)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 124801751228515) (leaf 5014111)) (.fork (leaf 54319569) (leaf 62127843418185)))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 476665144109)) (.fork (leaf 141304358985967) (leaf 54628696190))) (.fork (.fork (leaf 55810695) (leaf 4473271)) (.fork (leaf 43354087511) (leaf 1183547452611514839356069363806))))) (.fork (.fork (.fork (.fork (leaf 29140078338053) (leaf 4538829)) (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021))) (.fork (.fork (leaf 472235418401) (leaf 51132995575837)) (.fork (leaf 38521659407) (leaf 99513654517813)))) (.fork (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 112705109844037)) (.fork (leaf 4407707) (leaf 59930430972003))) (.fork (.fork (leaf 133606166782051) (leaf 114909770817673)) (.fork (leaf 54893079) (leaf 137997233119339))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 58384719)) (.fork (leaf 4506027) (leaf 4243797))) (.fork (.fork (leaf 140204578791547) (leaf 4473299)) (.fork (leaf 70926889607277) (leaf 688339999733882083300511727622)))) (.fork (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 50467438656) (leaf 116008879808643))) (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 69825498701903) (leaf 4972590))))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 911196409186092210184164016176)) (.fork (leaf 4588015) (leaf 467671458581))) (.fork (.fork (leaf 26941189365801) (leaf 70926084087873)) (.fork (leaf 62129722662957) (leaf 460154348287)))) (.fork (.fork (.fork (leaf 138001528610971) (leaf 679)) (.fork (leaf 96216999387271) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 62127843434569) (leaf 136905775440055)) (.fork (leaf 4571565) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (.fork (leaf 96210421899279) (leaf 945862961526514563876414799934)) (.fork (leaf 118210990497927) (leaf 66527500738633))) (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)))) (.fork (.fork (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012)) (.fork (leaf 68725987057749) (leaf 4342045))) (.fork (.fork (leaf 16476112489837125755) (leaf 56695539)) (.fork (leaf 127008962797667) (leaf 4309289))))) (.fork (.fork (.fork (.fork (leaf 137997233135739) (leaf 58384687)) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))) (.fork (.fork (leaf 135805324288227) (leaf 42280214599)) (.fork (leaf 4440541) (leaf 92919001391241)))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 4489647)) (.fork (leaf 138004750229731) (leaf 4522393))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 127004935774343)) (.fork (leaf 478275953455) (leaf 7147429601283))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 85214097530899)) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (.fork (leaf 43891023967) (leaf 441898509007)) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787)))) (.fork (.fork (.fork (leaf 39058595863) (leaf 762606125262424593148619816980)) (.fork (leaf 78624276406403) (leaf 466060649233))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 55531042054213) (leaf 133605898084451))))) (.fork (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 451026428647)) (.fork (leaf 95110776053797) (leaf 4473337))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)) (.fork (leaf 4407723) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 4358523)) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 4588003) (leaf 85222151577731)) (.fork (leaf 55237185) (leaf 4276489)))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332690001999) (leaf 40266702889)) (.fork (leaf 4374837) (leaf 109411541508227))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 4489711)) (.fork (leaf 57072417) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 70926621089889)) (.fork (leaf 136904835670185) (leaf 88520954912905))) (.fork (.fork (leaf 56154801) (leaf 443375084243)) (.fork (leaf 1143928535577249675704961974350) (leaf 62127843434573))))) (.fork (.fork (.fork (.fork (leaf 57990033) (leaf 4489645)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))) (.fork (.fork (leaf 66528037642341) (leaf 53286355050)) (.fork (leaf 118209782145159) (leaf 55630449)))) (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 66524279136309)) (.fork (leaf 4243829) (leaf 97318390276241))) (.fork (.fork (leaf 67626072694811) (leaf 1267728283084220674327277469824)) (.fork (leaf 119311307448473) (leaf 4243741)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 14844950634499)) (.fork (leaf 127008827564131) (leaf 447939044063))) (.fork (.fork (leaf 4227369) (leaf 4325753)) (.fork (leaf 4440571) (leaf 114912724066501)))) (.fork (.fork (.fork (leaf 4555237) (leaf 454113813233)) (.fork (leaf 42334217674757) (leaf 625))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 92919001325703)) (.fork (leaf 130306155323469) (leaf 67627817787491))))) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 136903762043093)) (.fork (leaf 128107668906181) (leaf 4424089))) (.fork (.fork (leaf 461630923525) (leaf 445120127705)) (.fork (leaf 58219437) (leaf 70927023808609)))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 457335431929)) (.fork (leaf 4571575) (leaf 649))) (.fork (.fork (leaf 4374841) (leaf 85221748859011)) (.fork (leaf 30239724216359) (leaf 827006209981051255601953849414)))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664461493) (leaf 577)) (.fork (leaf 4563499) (leaf 4407755))) (.fork (.fork (leaf 70926084202601) (leaf 4522395)) (.fork (leaf 56875785) (leaf 46734412161093)))) (.fork (.fork (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)) (.fork (leaf 138005018534011) (leaf 97318389293101))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 65427854876743)) (.fork (leaf 4440501) (leaf 69825364418639))) (.fork (.fork (leaf 4260209) (leaf 112707257475149)) (.fork (leaf 1064700371882249584611597336622) (leaf 62125695688749)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 1208304440598833875863278780520)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605))) (.fork (.fork (leaf 4366867) (leaf 46173003905)) (.fork (leaf 124806046703747) (leaf 58039191))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 643)) (.fork (leaf 54429248413699) (leaf 4440525))) (.fork (.fork (leaf 69827109511223) (leaf 138005287166179)) (.fork (leaf 57629541) (leaf 53332555702301)))) (.fork (.fork (.fork (leaf 4465183) (leaf 4506057)) (.fork (leaf 120406926254107) (leaf 464584073995))) (.fork (.fork (leaf 29139004465157) (leaf 4571583)) (.fork (leaf 47380054034) (leaf 4374849))))) (.fork (.fork (.fork (.fork (leaf 125909316690019) (leaf 737863646672391243276268879882)) (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522))) (.fork (.fork (leaf 58384705) (leaf 130304812884013)) (.fork (leaf 34637770743847) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 70927023824991) (leaf 62129454243913)) (.fork (leaf 118207768879239) (leaf 633))) (.fork (.fork (leaf 4538845) (leaf 110512261243017)) (.fork (leaf 112713163448397) (leaf 66528305913909)))))) (.fork (.fork (.fork (.fork (.fork (leaf 57432909) (leaf 4276569)) (.fork (leaf 99517815234611) (leaf 119311441666201))) (.fork (.fork (leaf 89619258433539) (leaf 51129505521691)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)))) (.fork (.fork (.fork (leaf 56515293) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527))) (.fork (.fork (leaf 7129) (leaf 70926889590881)) (.fork (leaf 85218258296859) (leaf 48933166964745))))) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 106115288703129)) (.fork (leaf 871577492225609516479219892256) (leaf 473711993635))) (.fork (.fork (leaf 103916265447477) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 49259331630)) (.fork (leaf 4407779) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281874,212692057483930019773614647058216423446,3961659608259595000986059673641,127596536630518583344,8448998237527640862274719798,8451416384296690532723298360,559878120757257931113495510918467672,212692057335377215059369014069516210266,147384471653,122368679916897112173,36775956590,38386765935,38923702384,40534511729,43219193970,44830003315,45366939764,49125494901,51273240694,51810177143,52884050040,53420986489,53957922938,54494859387,55568732284,56105668733,56642605182,57179541631,57716478080,58253414529,59327287426,59864223875,62548906116,64159715461,66307461254,66844397703,68992143496,170744811657,7959673704446862335775182986,1901354979468,1907260625037,127989809984170758287,15624128417435802,15575371702440091,1038482444534174224814238,303476245283290184458277055,146312696005,170726461638,150605435079,123761889481,148996395210,145238757581,146312433870,147384996047,149531693264,281811264703101614960239757234191732945,34482156471225555627140485267067092,114098213077,65204968779443892502679372533978,146526066145070976717720180980714884182208438309090,121467608145554378984,281815159004974887521045105129060307178,121503834853592469740,244597424051107799771622916636940865774,252573684006177816238196290913606439151,8153984033592630577723019506,4482700129461215894136961126892461297908,125910552822,8560440773122258826367439099,281815158975264327168581929053797486844,150606221566,1840079802623,8315993375545137908655853827,546820923350666465611791103906910480,328339924373105307060460657119346495761,15324652449206552,1797660381467,1803565961500,15320253865824541,1031704150026294503215398,145237709098,311057201673539447808240220712296157484,150605697325,126769088193474859319,567164715057864448183450861143331130,1846523040059,1852427899197,1834710438206,306806014093868873628156406454549713856738529604,15223485031092557,14634074856264014,14682453367886159,145239019856,281811021314183953288591506789509632337,337644682622688423273093138116352282964,121467801659600867669,15421421283807575,148459786589,11094136962882312617121872270763129721305166317991171877202127065442,123125328636371276131,15131114779873636,69235813989854400959545846600038,8318411522332272346358092139,126764729727234609516,4721985020816235739213540194724495855986,3268289863133344097525284802931,70581075010332554258768285503864,1051739546661867618931068,567179788214572678761046820105851268,147386044805,3693336544184603015,4615343940339763719919879950731,309730488805481682230601140518833459596,148995608973,123954087878666981778,15025548778312083,199394179373058743697148950166381138339,233962301555045857633859777429498761637,148458738086,147386438055,69927305056287634861903425376681,311059716959742275538589418610991174059,122296565148254540205,135573836207,36957871868812041734860469413126337168773555,127161046494980149685,1051739115552189626388918,8398524109233535368553402807,8345329897430965788102201784,8015285767888661174575796665,126372767029025149370,8371927150906203168004215227,8068479389395420396321345980,27585295333006009325259093646643645,305740289611161949215212099532488085951,38682441475266792854423040603865357403099593,4692738435204877347167925724912043528655,1051738754028333201691097,128386126751916298716,8451413137669663191098036703,125911339489,45110495644783211040979675639321059,90989004122520579011121121537226811674958311461349,15527370857255399,1041729071504341245628906,121503834854666342892,126764681347112178157,123918058929422537199,124314230557874655728,2003742097826665201880670036959400759300593,8451413137669733559842214386,121936281575574475251,150607008244,127161042247548441077,3367337155829698736964179202550,90989004122520579011160741663113041916900956967415,4736606528769869814110629977566932472319]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2336368361775236127208932191725846294468787459948963185815296475246312945533484048186581780190369115716205860984101865671380617774723540208969029475263559874703115585480411707681680551776407724867047246951841869508986632589782285129478001758223012538052655720080847623012991520654590786121944824059193880709637394445795877532567048594712869341755034982291853643786209469214670426615383251677442197782290647526655029153280270447225415481475721212449547516561136965482685725069100884478340568108519816195928739296051500776177160993254604151028639458863349557212733995552809033783082013014485555774866907783431193838335579550071482642865761487771218269195038435992516878200225163700115330761434022294269621756830354510226230655116940975457633570888596815526859760409799435535332296337763359785128391269017561773741764323225532524812430692211808089541058801867370149824171205138306510393058593424112315054634409127746587344906703079464726147582586378930215930574839298022165163973674785177041180448219934693139860355257956864161838234905927411994984244708194057505885263243523476958324847820340360316287764057080951320647494233537557944807436242906581239038224042795974628384529322075942454903988749019294598673688940753242727777185868930141450835243165450637890526681282485568282142305465219178235510783958202445145492660740408576332825517701109417286704757654535214419664501681059786921179279406805128147239373799562314567675657045566335081878861167548281699345030905090469870937664716084643607906455745244287442488888092095497888710265966091712808735762980063019098602252774475813606882447344877826283293795314732112204219326807040490055980594869905349804170998461221597743843073935762894727381125361980134865093411685546474592738569514973149474555770945375029662329856104454075186393059115881734393341089408593960759291457836128718970145398204783025005917272221212244802640421726587694660604875242561125824431090526527968546336943200168146568594606386072300228661897237733087567810902011020996829487655303004639135937789797647608556977676756986322443055613263530977880361279109783017326109121580473241189778137113808144595657386790402563389660168773205239789089668684138310294895679995091741076913741283054905541912874590618364135373658371929273490046970773736482812355030724812766884324943480135392332191958468140580283136625171427965900795788072605175447152764921508406943731333737039533507887761586406053410106927729466848792544804210715987412196911508233525636577141799538506339964342417333828205518851555554203924702060173615467994098036007186830218579656556709332727380161129859256605767406596283795888065215817400022492548932395769520942348149105464311153438515207102668922007997539534096424432470431856213296345469461827387182834574511546118138405528629878957212695268221373913682874796062141153500462003806380303531936263215750509392548958220103275484815390413869540745412634291902901081736623597473655143910917231071621302608338173015544435499197999012119480185523733882564181380096639427187208573913832858016664881208529585955942285132204213351662843868987125404251216839319111109964630645521963449800970213785436767798149276450045697421997230768810538088326931040836988165200276897828965428267416555870211888276921029228101968009135142642908448205376812317417835012095867485858563845580833712257335499983134019130704494779397086479442344257627501632549181850424998162688067740879624983826085585958871770589190473618877398037277574946906421874321651819039061888245892402524236111713207653099607252930346)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [20402606597,8533844405090736984523903494,1870148243975,41945271053836209382297112546185737,15122317612913162,3268289863133308068728265839117,70581075010332608579074835452433,20589403074207529472151292857833917951619998830137348627,15623750214062614,271179793743935201531046476141237637662,145237971488,120674974606304743970,69235813991036703948119510979111,4736615763168766612058005986942802563626,120540926508,38052217102712429733446032191787565,536111811079938383627946955227894319,14730843690865200,694490972544521808254545784900862554632043718821810740,219333248337025400654317630065960129078,69235815202176403069772645077560,69235818830280045900932190638651,147387617863,43893531317140859200334999466349129,281815078043705989663732045959830704715,15623756119839308,121900248380509000269,4736713942984869075854294350433337348686,4446932103659464068746516370000,76006292801014731719675900597689718104484476097107,212686296972554766592216386200314745432,46710264409,148457951836,1038482426519775446143591,36347989618887512621907166960292457,244597423575720690355786573903255999083,24015571421208787734643801228251759,36997412994932236559293698757726834,1785849221747,122296560900822831732,1845984662160,1038482372476579113144977,1845986103955,1857798705812,140938351253,42269611266746657269405941041074839,14808364562631199524194012085828302203164725915,271180036934751020713509114522490376861,244597423456874819511891398246761239198,1031694024579704590013089,30506536735829361033118341839622820,87698662417539290579647238662725946082886503797418,244597423595527730689330853911855600299,65442653266986685515460004385456,536106215563154927814760926042755764,1363497327545327915715291972728760599689891424369599279209222846,30506011840789485154589468643824321,8451637450077511537241461447,14836409692426952,8207659807780135383183833690955486638293357264,4833217762395335503453115126482,4991683760158820886944415486675,52304895158828499697975096025541323457991009395890454761635389193645916928967021290,25151445798269497118827035401327340,128386078372599272175,67037232481264139153659410846466,66819355034349912225277164983043,550547291200954917733072121261822724,554116995291197611727686837488161542,555901847336318958724994195601330951,557686699381440305722301553714500360,559471551426561652719608911827669769,300704440711422201506939839118488507364824683276,15276268031677197,66749917948472047085753479566103,8345251977951424170941322015,8318655609919902329097786144,8292059241888380487254250273,8238866505825336803567178531,283144549279841255679351079270186554148,9833197860365142662722582444608522269206364668666198790957,124314375698778886960,147385455409,281811264752620426343080500554430124852,2480178047137276058304193547310433788739805903950647,4338039321449963725856814863160,4337971620718603565688125330233,3169280043743052467044669723452,123918058931033346878,36348613544293647100473241506714432,303467979844908465599124293,69235813991036703948121926898502,8451637449356935600889205575,38682441475266792854423040459743572257477448,4199311454362698736779508880201,2931588308253025844315112641355,27585869709377320450984302746440526,30506536735829361033118351235912527,37970849813664483375029323816407888,25962603507745050016945417319519057,37971156855437289494456716139041618,34400759437766595860423767918646099,244597424051106592026448963721682654036,24015403004543931401038843736167253,25962752096817538851017280993006422,38782482959815263049639250856088408,36348613544294089912409603643020121,3961659608259324778411347678042,2614616411533125878225601499995,4516285764802221305012859179868,321692972949234104031969997296585806685,3307908780684086572792720855902,3307908778618033211142551573343,3307908780684086572792722690912,236621000826574076888484617188686304098,3248480404358026903089244672867,5070913132336882679712627823460,5070913132336882697309109883749,3307908780684086572791647114086,332327446071478709594743429250420478823,3723869935610413541557664486248,4674761435005335321266385851241,4991683760158784831759117456234,4991683760158820886948710454123,3070166259093691435659924542316,288462110706147077643479683010251002733,237950228842168451241629766703257949038,3723878398533908756920509666159,4516285765982939033117443494768,4516266421989107470946063881073,4516285765982812925730270483314,4654951975344502349295367426931,4654922961124831598195174478708,4635142517454610866992379990901,4635142516864261006841076126582,4991675297235325671585865274231,4635142517454556817199781778296,247256204075952750948333933133501698937,3723878398533872701730916668282,4338039321449963725853593113467,4338039320564501984921908876156,4338039321449963725856814338941,3406956072347351475513652417406,4833208089955706870690890388351,3961620920271913868842934473601,3961659608259595000986596676482,3961659605898141536976525071235,4575714142308998702819847902084,4575694797429831507103957062533,3367337155829644687171580990342,27585315112239720600590357585597319,2604040667533296250831034475048000211094946550223755,11107018054345552226680508951688139331301643150,17886482683724484462611117558742764188945847183,8041882135920183016419333008,14735242274247569,1810011362194,1810548298643,1834173502356,1869611307925,1881960846230,1894310384535,44947780779418154409083135273931672,44785719597174923942692205560664985,44461201043516497215909049540088730,44947978874004137306083783570953115,44461379309302662587322272380752796,44785977091124784314196519618745245,43812421430149504133847051557016478,45434994447018386152554990564086687,578212478041300879018697107773461408,41864438482336106327835994766054305,43000253420140599871577040838071202,578212002633638396551788109022761891,42513000181990477314493308056507300,578212081861802091551879200240178085,350930876540270651635100593584320811942,4736724327786591513479189408769348866983,350936555694261590833078013374351938472,356253467677401254324693241615473316777,350936555694264008684753275828303762346,146312958891,44217812128272677170821682524656557,44217990394058842542234905365320623,44218069622222537542325996582736817,44218049870799285927118155486925747,44218168734806821381909232891007925,139865723830,139865789367,139865985976,139866051513,42270086674409139736314939791774651,346284257709014385277914688663370732477,42269690494910352269497032258491327,42269789607494636109080268566762433,138791064514,138791326659,138790015940,138790278085,138791982022,138792113095,138793423816,343623854507069263137482427995545342922,343625801717446971383782336996761867212,145238234061,145238496206,145238627279,145238889424,145239282641,145239806930,145240069075,43893095480028267547037878207058901,43893293574614250444038526504080343,150606681048,150606943193,45516064608692549449367529447625691,142549750748,142551323613,43081085991640702926038158618203103,144159577056,144160363489,43568160889042846643447563874079715,43567685481380364176538565123380197,43567764709544059176629656340796391,356912402521302773063167725355582362601,147386373098,44542132587345121000604190248211436,44542588175880964269109152603313134,44542568424457712653901311507502064,148459918321,148458935282,148460835827,148461032436,44867027501375695995801217406473206,44867086978116139380684467528078328,148996068345,148998231034,148998493179,45029286778204909359192795416761341,45029366006368604359283886634177534,140937303039]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3292288704946099140413975988932465740722762173364389327001114218770905157799782345253805649173992561432148247384942048120504368652671236719072123878770593684580471320092694930295294894411662719664071833716092686568379819633080506913315107132412546471530618083779817125476077921452841166918433351608511871665034226225809204827892404522135054009316612607552485115407569596862689724935764675264871147348501631042242933273655228939400359561954157848453275483008449319210889872721076750853613885425226109047435204432469850843976633375399609704378275819125323077485253045232583128318690761151870346826861244958432704560066643214085516598884690041833307071993771878203335791122055157834220495066559246250880381461456908437578795133270719270767144739396367140583938988932878884164853110455728141819438332963933940670943012331069946483021925682381026432512652243278816667637485521466728955389370276915504255279415022574102185759431386406916585322157464690918242834926789201947617692164628047581498274172099765578531614240334527004735933603424210984036684109056339796599378396712490965893783967969367084882077401027539685155733876268182258270393105818957283443683325184855816284563905389197104626536522868096638403915411476392316990133340616982947242506528148822513049699723051760741058096783841563450786917636865257645115603816822281885799804163902261762967455649211149598734127729542177963604066111513742206448733417686926398571221066691832847755560868553961126181153658386631699293126812546118872007085778161113201772434987271676163421134819547888127817618778308115089387563631102082485858302341233748649228400498458662606294363140213450661949667937976428868982598224093082499999982952902817671371619662933699984778887385257500228497639444071534723740576604425982482287150495182738576382198485228791448199746250083232739935408302257308940741281556007590152299187047851808293264752839744283539458761762682890911721809169029242443646926259322134480565936246766735409221495843072691765995677312133076403094459050573484197619771212907368739977496277612483548120633646711404275878076396008241609042870683036575337189764545753055310232422667968379446377375512229994999517420585794840050372127079947028974258992501113487049157684926080963779411479482474603046478833564142674080661978751257040346088829725186070164073345516737198918059219927790084268290076242351709787816475640165558654685031118869740427735355919300923173294195902185171536244606063705286251145126910139114162463673534858737495328351125734813518156834598318391591581870064302862661374999048366515966989171971119536715898867190848603692790090170348051518090085829144606902019518253866567381085705698127094095668609587968605445467044554007119094179078249309593886702198576521663638257537497274627050163544617967993991835772242184523678959618636176739345342906312142907463735290714917189210618060558668963523148203685599749015377815998891686424487276849135644197695808828274629249029894472901630032174616792202039527341996894143435118755283829296951236332727694328450802627707157203182735682775908961328640078039246016552971909570137459463252798124071075969650041892316500485944583895422792097647519297047596966723890311470122309319394040351645482565166675442364112056281147955115830876687025105436006314097331852712067442172393189508232402136776945812430920017700022564211659585445030253697369390214934308947559531042401267064844796168077644687788925765238842249590550743892263995316816827659635884757207027625038514451963399842799335248443038929699269257314421279395007154084611975347366047327637123228147975814092545165594264730752928448464671152604481126967733883858369074215200073775443973455726702614987012664000364908780911406116010819224161126748171331238124190992031552899522610374509091365663775958928837314716938669129253401122422540913148402791058485277923487730329535369856678)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [140939400192,140939924481,140940973058,42594209048568778996280188279067652,348940766490208926629097656236666721286,142012093447,142014452744,42918648374063510722972253082227722,125503519517135868941,125539552712201344015,126296249811261002769,126332283006326477842,69235813992955435547764557419541,37197079028481023812825888270038180886058007,124314472455802131480,558093268712135992523297119877665818,127989809983096886299,8615846824533484254498001948,123125280256248845342,302755973179337369777834554690343108171675046945,36843219267795729181776880734129774940722213,37436641802477351845852608148806864606434343,554523564621892117937061686239761449,554523564621893003380777224298435627,37436645790161339200601112303943583505945645,37202557447264359055945085551459665806038064,124710789224084608051,125539504332078912565,4586521565243464228630873813984763253816,125503519518209741885,125539552713275216958,4601143073207005451210001295472451392577,4586521565253371375722615702271308928068,127125013299914675270,127989761602974454855,8533633080181671171888518217,121467801658526995531,4391782442639704644331782232165142598732,66314175143901789397270967456847,66314182397456707098240155227217,120674974607915553875,8100778310805555430850565206,4453598765664926688139461968050586981464,298786750894781312776087301023970678516867601500,3049092192575986951805936803254530428998750,2967424424514961720574726897470906058249313,2989202495997901782236382872346539223782500,3010980567480841843898038847222172389315687,3021869603222311874728866834659988972082282,2836714115847855007815440174424582463853677,1796777971756205066891312161756930212205679,27422946894268903300566948704785521,304413576891686011279253352534727824500,34401264526975211570229864595395702,34401264526975211570229864594412664,281815159004980933183323050757121479802,34401264523347696187571036261454971,34400789154372610601545474997752957,40080557174451331428278888808518782,36186334530543126292360011998663808,36186334530543126292342419812619394,36186334530542978556260243550868612,36348613544294975410179333151954054,3169205089899514502266808702087,3169281252668908119269104424072,3169281252668908119266956416137,3169281252668872081673844429962,22554891218279445370613413905011852,38620203875945421084130078857467022,26773998937976215624573411356120207,26773998937976510772478590708946064,21905774882800077508576728058008722,36835133924361464179374987161998484,40729594281769365617581106337092758,34401254644007079032566122948039833,20203310429922295510724108389651619,220661827365028850651958753277446886565,52304903301343197729159278910167855631731038592827742111203759914626794001749087399,2983762629694529639861422054052716298441897,3005541367739193020033206469144709516924075,348271771372936963457483504523099313325,38803229741518084215638617454737763683701935,2918412455503597612644984853413215176398001,2967429076082324593615180072895991424292020,2967432401262328468139465179081774431311031,346278578495595070196581451335937365178,2836744687442572381413774947629590805648573,343619473387689757902320179812118107328,343620122504025238450773837215376676035,356911753345538916631358250414921553094,348937034487164901942389065456498054348,2880300830408452504737086897380857136714959,25962128094038380849515685307487442,90989004122527890414204376580424069034048866063572,1132582020774673485057561870645615002916054,10348705592681020824292353846383171006001583320,32453905642403498421548423659656410,34400878286055439148925267734697182,659893331653958006471979160826178525357322985371863069931754394848,69909253375505328485190044751075,8533844406189608695457748197,40891873363218994400296418521289958,69691375927705657841269740213480,362234264541587750314951799998160934122,1807661689774316348168214275873845123880173,233962301515400343419901837545875281137,1051738321682768973370618,8615847119681389467405227263,38803245692984348947674147566317570931692800,244597423605440923148112684264401114370,317876058045839865010221306329915910777189340419,2528404880461934787651804386036158514547697337341191,565232676908339335781865885956936995,34401432883192891425335827228759333,281816538684202956582497904731472631078,281816538684202956434923952141796218151,1051739150345117590459689,8534839054684247048303482157,104664517549140846507665607831056818354871584518591917190354224,346273872907291947653019630327359214898,2513061521995460338947916821130422868434265986667827,8533626586927744031986619700,2513061521995460338947916812667499409274092734485815,302800885030518934490425875743902335055289292090,1355837163295293747889716619219893668255040,300739710484288531277291737538220368965737846085,70580908382810644895949970019656,169727544830785802219418140227809533904083153980001175573839,559878120758468183801602772959040853,32535322462355480378041288624575830,2989207147565264664949718650439538203858266,298786750894781799593531869921193022049281185115,25962752021863400093087530986476892,559878120776602071095822210579633501,29858083918074505915017220169569630,297767842768886324823196557418796848479,8207176769799798247726585184,162052959838265000531705310262532193951332410716890424841571,8425041082045989695397926244,565394975812547989158280073147684199,3010980567156293577258751758876491555902825,8424816769656296485252339050,8478009210553350222332925293,112692685562221422453917425194896618833640752834509375247127922,244597423605431251003181535152852735348,70581019603985004606715928286585,1041729107541934894617978,4736716620163874958363874295852024075646,69909257002875335211928843457921,8507248038050211569595913605,2464386533532305848337957360035623592648145072297352,38803245693227757678421519348375144378045833,8507248038050141200851735947,38803245693227757678420338630653637400630669,244597423456874818921181256715626517902,244597423605431251003181548347797771663,69909253375505382526183864833426,8533844848983537250784548244,37402942344762236603158800780400021,233962301515400343419901837537016911255,27585225986601521151303505958016408,568964640277831013816945857177064859,69909253366503371418209307628957,4736716620114336804020273774250097284510,2529427459355003072871142133728968144494813825045922,8533844848983537250785596836,37212347225488673046169250783704547504428454,4565774347430590352562120299943,2513356829290989868339466459415413776418571836986795,244597423605440923148112633686866040236,225978901399467791160198382917081765293,317876188716927786628864215040127484164979463601,4736716620045032714592621933237891929522,317876188716927786628864213859229603277596169653,38803245692984348953716414922621553858745785,8342603025268195121953215930,233962301564954213651349202958898173371,570911811031785120832488057880516030,25962742118343085755980144152942017,570911751599765191739505286534174148,343615903852027070285589506895770359238,32534807470836656922542327879439815,26044158991487803397157138762962376,289507942946751097265197810687916360816799597104476811751969880205292890658259,42189630518902695124854833274688980,2836760639152245844195496249663846274995669,38803199168624668629455003637186723779581398,244597423595527730689204753122289227224,343615903852027070285589522295644034522,169727598728043317512927148927106977136077817248058309711323,36347989610424589072672802137445852,2836760638908837119493196089317222885529055,1393934830928694497194470562658971675923938,372865735421481265808187716252683998691,281815159004980933183323050761953777124,24665990914442893041162545829457291687306368485,111085747517962432178375463102555456231118549840726582411826662,4736716620163884629770197019105312511463,317876058045839864891368178683899636210820617705,298776765779934936625173382496860678180902180333,120309333018770789116161411038318925296,25962445012733952538744328417220081,3169243775968500065764688532978,4736713943064097238368702820807143462388,359574915797101804759550279690024588789,313862054662939795986257278021062068255519806974,35536663516926800410136913878685183]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 477228113213624766203239101993951567646354960721807308728818043795968083358887635358352425732402052320853979862727962496727159484585201327981955051398519813469163571292237141926468173401809708417035411559386127821885278907913788030225262480289421729805247273425423475869567873831928668550950889049032676579339875775421112890530639569106458507372954927362962442524429236506989439743597942219669848297977110609932809725460285324268442840651875942099503121693296176979318547189780591307855824709582811198910314580689384589479403653160166331540833071170701994610535903466517471964061271528309462310389282341178185547228807445894571160153446341085832986875188163681738017799956668949796774549937247806419619771870964551055227236037170099298620581352950895747908878674585236481029331608451425283472570258501210756754240236713534149328071409902290914105997984061159656649030291363057997938071077892913806266797232903576342255546811556142766987154405877281056844252089074888917772035601201469592123652583242975880147579998239715764729161946194181425102635181314637107194995335278554673046515302492793730875236351568506631311459560702002363342201026016258626778078661954001991961502603468834373202265467115746749247679507784388741171354435731705861222091651432559609188896234842496774299601460778163640289752604569306097270271503858488855264880658130956827805942028776432676986579923568232224728009003810217074715831297000557874726563094855386476565322856578320648316072530026948125539835565538877940761531838466960375630055680889811442492193172589339411296465509327775869360487997892579699564885336143506087843195391243163694816381673451667364512893654880585655669095872791761092996107572056041098761178598388275240281002381542963390454771475732318742105835494795836315726507074140102236159427872418180830366200972285731153028864017620081213927479074045381251870620288837845710536726789320173631389584242824154244960493728822544447749327699411671105914889388470311870275393361263119784710318033519068513432155223742633776381807407975717776345259825348006552923714815135942898114216606772551521554300781952140698875614060941144301175153231808296109149316494436484399899554489152187122419124544369798352332398298121894353404919323690315649605367797856639751976921046897605772518636436074568959657804122530034893011548404350464600664043423497827032355949678117449662210680843745933278687153425141499859389925599105675985662688365682796182327760254890414539256849097613662461006621414709010169345669292486480820714304738244138980766020384842177399612523492154760639135701651454549924257296871858754286241103447895159878241407047250156141430382821075986441789600611848817410427696464145538498708443547349559157409627558802416999036602994980114361331643283770378108911676833860004472456559939336519681713555403087754977335256748264562270473833757662031720198295700233925711894500826321749049619504291185250680665943487212690642177049425466261189167926225619892916110840769228870045430728875406977634712803233518658016859272307365740264575554712196496787960500042630001162759499168448859170011177642105275586167428707042000206276588118598978802779515866377139409377855182791902785873859666386189414914620905562938976223405178275751177496198902412260304796568265790984808476634253717524121765561605673200747652023318079612580712160126036258910888679919564997326600334867009640508210590338418485551332637739004641835480973446731038136645401940631832665665207648203502412897743246980252399135745605317017516562723882951171038971133875481967539902549078480915705762215253715294450389184743756682586077779966012551260671062)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [25962128094038233239534298612110848,34400759437766595860423767918614018,34400759437766891080393138379134468,4199311454657918706149969073669,2480176932252467286317623525560237325929186737624592,317867902244478330172398832519661052210325755415,3021869602897763608088399082635996689438239,7620850653823970276356374848230703264481717702072043285269223698860706230348630061995212357736814469225532877828238277740097511457414077759524771744410511709764,303082807224774321541270775560430261834,1220808812537060418671641630657257468498747060571596509426265554720435392670432433864486751087220196742740,340303219753809861936790354383606683237,32453885830527166342785341260568166,69909253366503371418213602596456,1116259766574156645925448373021977866409582,50423566601023920397320979865697018188787551444934432104060538,1050918240397665323968698072262045245642364,314486245032081398497848641238186864394414851045011122448682106940844610790035099804919115111834130202416115010542363392464037606670309144,34400957517845468795921689612588830,578199039156478248738738522048010016,2314082280026759870725047651201911092254497,6106192650954706691718751085419825911500346727732819892003,578199039156478248756772711766791980,359574915797112685091926811352596944685,4516256749549478838175248717614,34400957528725801172453352184944431,1116259765843900762466087798420162444990259,911708759408994387776765871751143678381707147418838228898068764470,12114042109961837263580115423927222247247244534534168123192,8615833542823565050775148346,4480842665468615958377130349704276711227,281812644075321763204773898692937881405,9590436695133930672463180956031398466312935232,108674751907429164143803429389739469442715860526448672707385157,123125231877737224015,281811264752620426343080500552014206800,2521395088601176248318687021396449200154801662072665,25962445012733657318779356003669851,314449995141053254285703740043582922826136831704191715186369155268973358334559091674152910087794814006156355553314703120374400288330717023,314834761338691853084510382245084911214282151781,38802204917687013895478422843031132371425133,8369199392813455729671116655,8533844848983805534307456881,8451637450077722649916708728,3353963145587156677218481935122763489217860512515562476204363340407706097767971136802494338,11182308758318382597363009750261101467726091154903851079574,70273910031268438621582101353676426990204123768513380292982502330553203738964247069021398677253564786991426287764391434170,759417915073315927972388113306973731263645504957042239510406809840153696205,165382444094711983471235904734286423732674996338304071964624,24015403003335005581428613681813457,173086936721102477088211796243438059633017740785194110457814,816422013142192735380213071119504039673913484522393527531751299041357204574327324250083784183369554133061399861582134174526320420072076694121501272027139782293983631232750873074902304149005721106462995539900107028033929454449980382508233162497865308805088,11676264872814270223375105292403449146884825954473581476138447196745208434112417680152516499384264205115180674579027996310128224096786387087611710045224540159]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1147040467546915618112181408612856981119086340091190739442154843214374264970769485463940653326070899115920421507058654045580425366753198079067597076212890181935575582379303127038303003666220265906382596367340758287133026242609555698521129645444007591029944837672850050473110166831837122923823396004241296217864552940494124115853703051703300242953377925626521696988699464563145452074504507002119188741335586489515877052923838416541679478533386106102487819918568329700877029191792170221436767066655603775154283441753042734399377029599302438378000688570468256980504858989140309943933633652463544953609382535876476206416988680331783716492123445954367726037794538382015604107188545132255505999599589965877017006502999109881007241155534598462648543407668622182924642729795812743583969466032886847629115032071243387713736172871191566622420400902912327869129497025949207757674649699778467061477044580704070861137561682831561435938488011006753661061626834223820585805379121731700815266102647946948228792235710974914107595278798653725720223709837577715825824770691714419727934368264813924726541518905245297675768992187634922922204443562072406159122052998392037058759555946626103653890580833255453930230251710308334074878797548558966675734105036575106980732759496768668416365436250564516117154540986615397364367531226213269667539243966794711620383565173272236339028345633039472247329290999987571515304348665915797850881425114308053287739740452499710540871987496223152656514915833372892320591737284327993398817828919006156510397256740613955258163531672705820648094347829640189038117355958993971558229267146620239959528779495422127750936415012999528904959891520066234229188710718944849807023687469522248934590462389078637846084368611101998839589906813139424077340541662371404237799247716452171496956338050659481113448553068742389748424801081994189460566469385853089155550838358128149936711320770311891710744699327131150655619604867579586530880163263045693495362968175071098488392097680748974170692001830786928328362717900355776613957449323152839914025060265476358395647997971137480620246343779661760161334693419920817576340133029790207367977090578591776381873237016006203973802698433812925482637592962686106934238111890813079155073055506907664724027927585145287091683519074481259685049093817180152390034898284914236607609036163558978854910986097120076890652434082155223192910869636160384276205717707845099349065592518142693621901616200227961118837633123194777987171102286345711731728542824557687061740605756498821269143043325726167139200943637103481500042321399417245574240110204341892688675909366062245654146749651916872767191148966915493053171956315559558124624970249644078022499680267267294527739100108985901163220701664392232422292314221775237985630988341285446432604685012376198529663439444278129907942456849317225105950118177055271517474889350788433253028002479290781210332094679056352744540296752657903057517684422996657679164623067953255242)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [38385009172491852329795865640253066103278342796347338244555208848143488486815133592686509933003561098159201475995820125880742165190965,281815159094112616011870430549858425144,115709614396,69235817621356081910089396623680,70580937397474190655024633321798,69909257002873137187029310806353,173087194133193652385555768064888799612925465190351770360149,70580937397621764607614309734757,271177359656683338692977124710313367910,11505112769530528141313956192885691002401145345129552710948284897645,24442983462457586809747188646730808072246565230,11503467068347899070977799020589074489878012319489347656898936052080,4480842665627072283405659060075736701297,38802234160702921163622904360303588893792626,13560244974684843428190358614485260698858672764759021033846,306806014093868873568729236397474122205207632251,343615903852027069252409709181450131837,311721247615375135654612591479788149118,34400957516636542976307060436867464,32453915545923812704590622852651401,32453915510864815857366645963200907,46935259019867238655368986547285178687449297208255998694060967028088707472,244597423605431251003613933502228601233,244597423605431251298635693903765215635,70581017186578303019437413931413,28204101901742703500247080851918639551569519335303229134253824370461259634835500978539543501220,38432053344993552248673372393929582379538855,74910434220073885225934301346853932751276954032563,172477532835062244841323091621024278457308290488757,362233209569035489492563294073741777334,583284198750181033359967587170429656699095985520153196561536556008748237112800018911303428263263713856119227735822138614061500,1200343727941772671467634082155428746525711697241709002,889054835501189608576096919055490261534687640166078929,4660951429247210675659471319725650697976883516397820044133861795760608053936428920222247210207325301244697069,8378060198302284767370759705519234629867296481433534632172465999311045537812149272996646816750062,278528698444983048936386164960526919634233674670891431992698334159713117064290500365523444,13384340934769129796835717985914481019675246082667699896536301607000753342660153148261862277388799]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10814777880008739432484842105368940391891022527361448799647696559081081928506016704145017386987952236799818193292696491872720270081864202990440136529743140320245743103681659232822237721245404324349304962624210149431506730178036472299276095399305425572306946497730637918356938177822868727856476821754180507466622893337484853636123454801393715890334333102512389570129927412805686416033954321352311305029151606076180340164819392830044990895915602162910438217019203356203015539057713686277706138626116319291996663238562690798054457445800768245439237137592421067190268648429127213447176740001937185742470786678239998276146157545050107980957200728338305913050731323163083516968169031720250394462374922506545680808631582654330758842176764373791579996538337747839054780626142099259486843704764473303078573639484277240820968452239272796669979185175675904648741444603392249185018774307448264093598652904554834262170067676763569329972497816058034750473874218940057454117389471494004676044683127729281552041382781051259611771573947677354712004438059530432990819320162509717773037343827856173779997101011039009029700833392871373013993860018807148496375831425271229428968430602845016225747319372907833934915868242384584039778828227033577515285909445840850369801020682411638257229339777077368954427722755111896876371443046482952567322726156671363611417762125157250212837602882049338257909913809538381114218540855637907416424108375097797953202004014597872886936020130951293094947690064140489417957827700629841599321015648821629294038551472486049640215285477430983884432814914087497604095583723145914805878936395174526801254032605894437633847425946330701598682639560187791405360983051782165968127839471858208166537904315062957251032916535295545251739516470572378133985569087070174786032026205472155705286897729016762693645815937113584271201894387447816587429779584597974756632086596538604047368606271578513019290889896443491369154111885389478787842437337332135040111111734373277503492036817754223371325644902170765329051854638754642028035128548453225059164615138326004345364248640591036617640245267183777681939994574774894517655038461502107695178416431455646561391111939015562284760608724315094098525052478747804869382613948424235231391865158884480072961123345376496259341372006804327779224842531805107397775529594973815043385067745672862914322624908641976540558523305704796435843264713341337794806345305700491180934908455416812177130171679392078884188233749159563260056422514602098253614241895959126422648720476452339912388421171612783133065881597942282417296219548892620301380641808629942532351178138145682322123942577205594213868105659217681816544183262287881239346499139412338028394174538612030652796465533495858654952889381877761601239757856705389522983471449153383660402203992748591486007917704777392500696964370337899640234096727617620896756581632735222352592774365492)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1047162827177561829410108195881051617675559777528626282822540811050346554052493506653891336708,29858083936209868948762554017290758,2464386533532305845092147895626632157083527604607593,2652194257668997806079583768635600828126249326641200839251424977976247364429970104713562955867920686371500730792419012080417370701143365229316,2512329968273747150518104591879995552361617253571334,244597423605431246871092857040033717000,45515866533447165894775914581728009,128267943991086546942219927174164482224951348369433162807139493580490105736811170200339814921286521204477926159,126446508816,70582535575120487107002453236522,362234832528289651517136359332399618948,2579199288339713026758921670122583738788101414198152,771984606694072862580052629642932913350359933403345721226462187288928459701,21102383075645657891065429925176775647438409648584403404205344105049243146158227139922031337795397079655033008314268619012885081389063521838406655]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 23844076392904866740742614121163690282668250711314129765764149426479008734434937533208007081883975550825656945630647237200822327572059798627968620716501100348083858394417547536258363015368290633460733184873578538252737174862486926548587214916560805105435354564653502744542334580853089733025772283036742921063351787746995590855368770095990644502930279630864812887662012265236505764954342251622117432429904370043492225215543787059355207334808163702346346344872402308718758852677340817690615727336232078795110314461439275703682648046034248202093450290710474643700915441688514035198154047200868788514311696997422738696611977896922119990147777646783887072445525446747861060104883015013112149582042937823041747088017213481185343749440972678814118540696493284337035102200784465687564230328383662438141571928549715647674215726060269484101603010537375505655008918618479994135635116518829731626958258281071689051123443557189988871304068092968058289153303240906642133512153958765254230691077929084664392365841334211126558634162114096151628944613392741766534265174990808143494798365328968251404122056467519539393797459546880884948447965556198357751262675680722018200012936520941622743724919066827759344084169713474821525277878794820725056452871620044956996466995750126103678350735351029660785379341663795013379078295896300423674942375722745382546455309566752365948355190224658208921043150451622211727527644610412102357185742938366780055347812064645083932062129229400269168283880369012298737105723126727374614784804104206920010162545216057899832118276278517742626219238099624233453670729531275708032099334041441025346017759361151551928277120816455352030037136605235330857480237105705652183716288614585542377164839308689501770935570235451793302869598233437264542866496388602266303743638450487947510101610694095120390163058002482671384898380272360851627414465355834936023232952093594451878790827469469307295552590050884622547711631161371329364327857778168766897815613923792949668930200280559095650454731495065691344522725856896004581439287652333945249263838761101382401142803384208506116178036421012732651940258070236800189284033682181353546115753107077481432846317037672796274862474218319391555878349488316164229977359608411536585873721602610034382859332663317837381137315094964504893417349617789515260302759597141317658097496652216263679822026115521518899402941910456189840353984930181311234545918612809118583019962758082679276459218755109248303548911752775844100622646615783809178305026738425065595809238521607650775775715282654741386558029047324350077111547756225185879753792885686879497883857772759078891253611287241960181786493834703483869918798780147918622899668660218050737709203847234662857749192023874065510623486529312885361903565072531778061506938074086825272645966719803873480545678151173)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [37484091779335958738682413620370440,136262178536884356192017247419268078785,2463659707269120282523877247175402334670593573199098,25962128094038233239532099051986171,2967429074622179284755004903104882909027759,4736712157835671195200899325692905659870,2967430406040942752696154964602677319802335,11374746758839245680399313984875749004524592618,90989004122527889765097938574527782651182913265131,4480842665567651161519960793686439206384,25962445012733657300760559447678449,34482453593764520980073876500717042,32453885830526723620927572768202228,25962752021863400075068734430486009,38803245693227757678416944285591501492624890,362234426592839871549865009257445629435,4685670065001446817602034379913704358310344579632243438056055767595640684425645553642615758959277972988970579230789723612441058812,8615837084598515163938790909,4516285765982884989921915051519]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 10629351431476912928943191873712222549891129256391454643795785289361991059273764160966504351807909594825461143461962991984371725741892343258204996977732748883863074093998688781280664795374504453957070350313457816402608132485431684171695190497429549119120567248568120995044461764760648553154318729412727441348951968544849026258978474622824315616342762917048179545701473747132316496115120662002740381803444478684834953373767323214825414081886394668181596327250655198443158248960646157218246730894623946620942874376063873125719173422181895366242186759654426542914393655644027008445967173811387997334360941982520102593184152987302471752102665334140841994063019683642151696038692472133037676290647666345838459895968318544148105304945443452811525407275541500018434582685590166953561786709394473837737612800856462462976562738056728014165568962897402071178897542733095046921429390481085789363932730134280472416244378694909915411700045094067637249378675141558372743853181861612768436796414935280381714174668089024215330178305661804548470656917300330558093132717944932370899365822764167620062659479583916193168015380411554373465603169457146490021889703297055608850272158448026488190844783234124047897228425633601233848554301753304662289157632494471209856401234086337373214284046309799894770462195929505317628594573631549129212468863400718731890302440372123423527385425367364699808614711740621576604672022446821922132709660158496096457708256919354112028483028540113936713983009971823972279296611689075298692015041440851470438320284934253971091295389194220000669969048876432799172856222133926187797837886652122046466940027244245057030580986167029690997158079040150145046554748641298318711615012417432065814046460087459994738533612789075729928139130142636363088426261524275026973328626182337737318241685403224328913899334123542400549834254423034023180353048813061250483682413843326429501158994148543494702381828548025627644970362750993846074371800243570743937759672991442942361167045500533951747046213620662481888290244833396675928059764975156031365483369356154233728941574945623887608250282144848263231883993124331101842542251812426452659986575303029771141210425850489636700271955315104930027253260165713596657437422790597792901273981274998777314600750769833122235736053716894177164379426546482376975676824011454642771071811506906788054577376361287141664769804514614830202326133700586269985283553785917412032603202565350359431428423643982662203506799647684359280572484485481742800708567387622214969167445159721771111028360055756062350934855246245828487777797821201528123164347817423681472340974382034124389069669306672919303524536325931130560814929396127615503968363518108977095340617131163774927991847870610694708682084999327542636090598730226970723002056640417948721016395293018915617822710175108172441075123626512632461881921610)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [554506273035526762797588609878531585,367550121552175152984178522314863156739,2510084923373220425679951425082609582054916,2749643709685561103958167148714574402919941,4731700714220249408044254117523773038571463942703089744078249606568925568327093600911835946699660727140354231406799283302141369876,4762839094574145278049285136193348685631541116889439246631433703421531178717488810545585659268213075917815167858025983571705044503,559878120757253355600389289494289948,36483881088326772420108729667962233527574055,579418088755512222715019881052628800985666799405488089573121469466306104015365478206395699546929449939616386438903015189618229,4601143073355558255924246935057416068663,570896480361783624690214555511234106,51562171277198316145431947748634696072217205409219825163904511135510717279564461918097413834411629230940561608471543880179046460851001568985172188175940,200602295933807877158779142698305857785722914381383,36348613619248818948144110744542792,244597423575730362205263557666553634378,2003742097826675095728249471397275492589133,4736722380605930410362078749169836006991,4823762012657854588928950576582701149411485732356888847629998036950170273658749542390005930227125230412767234325569763133339311701,2504645057800341886315318076258040196669016,26611551490636024402067829471452829,176312010936523086183752267040567379059622275544492249748285352295483549673597563706110470060683436287865262232696099960545813026806735539359375793824,249909548930010603202969160271988956834,32453915510862602248077800548441769,11403613522520160696407019120576928918062450780265392001449481760527624753985693520608291371674418546282290492699142257178677781186322090,658570184945358283388359509822036546086384859497275054,21520037770629114338010619039982875742942962628773014783364986887329320909600652769222730287553516416541694545822307885024484473225972777599737545,11403657894035491632407120388062400022893768377567745523740309432658818354914087091468788701761159695952846854825764871766847805376798464,69909253371225737901083247812354,1431586815503929952081818611486891096552213999138624883963043596,2035840358572039958,6269230275418457302573293614209716904323983676846557688051759238613605073384812867298270499768771148629366042521159237709124468784864302626873909092,90988691901198763840966729332229237421823895904102,310452382157427416387683692066468370484522306333978622205705384280920579145798092003742257369651693326196545422551171223716921436794888107,11403613522520160696407017917921269540783312141481639722049174651070139293728793172693642523881331725494334595478883018691082513020985283,244597423605431251298833909461168725957,51357309610698945007897333474831342496774295886077006326404994263105458027933726090401819690369408930489916245585088932439689603727458850442459488559067,11403613522520160696407017917921269540783645897604643714300003365424030550875524161958430879535613226177091323967350964329514516590206957,1091205100015306886902431881979770390670900779694677586653125221640338069271608274669395927266916358107541642100292044320953475515187199242327291351087581511199323693639876524596123247821093644113440514047]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 475202171614637915323523015571162880355722547170787817695005725298239983020836068418221111229501993174181629591740074252859984869051188364613009576164815056464116669742077026164348399977926552653921803320973090888756890565570310971865224371803921696942110554833128469776638490446084893038865981408909803603915645054191620930485059361519793590102104336534707483337359232928260323820426378294971253611468617935934365024249657639829785147738883616980094411191305125664512004790533408219194904374621698094023689064962137932085553124126747501908847622305902475300135066147648351616379766528776862493238408866891908252756507258142547122731521224592774430213689354685067924388408448829443873530797597878332983206786644985067712652960565105563060089028745449175036655386535982608448673442842326754559728135658553407258672330433514220657772536491324713631694283610544831015743177714083840331357260236396085990299138093381811488632792949145873656684183351649731194854001063989683337941512537335865918052257590928273656573339256200149116524040797553408113508823877806795550359337905459112511854499303282285016655303745847410320048214429324998408683010721927456847108146217861331870327462456145153472960381885492568702859150397470955821431019819930771175150808276068111603863937439616784943851402990365237301744729038184218206461724999440326336967837722556115155528132987278838497268618058685659528502642044328981842349853287451548479061609496681408952149145489892787166153007780638921469566885890416083186899505081190005309260613907678391606961445597739051789559919752104764062913347943073840131515278832756401500953363075170820064489492264306371950829847393495161572158103517128779610908897382548481927283814455914196088818581315607315389256884469658020656219925139073710584166397754001505035214815297738544326353204237956830447780469200938424145216689839848509283809139678312987891557539557066984236059509650383430434047239461528438848411330706174577064699492703417045525839892024638786336271069844809725051046969302623868040526855328570223897854319836014334301453210073589107221780361283335627881356360629681676741909382494584286390085083806003967732740191854608884147128835207486239324064493399704503683681450635147078937768045876052235496738759087770051888542570488715191384087279803110922834128012100843971608062332684577976478811476673092850002177777530841643680692886484148337372493137741084173431629582283746584486067711513359405865330687081455647078132977460257972267913068227299550228276849301136215761491354066429993604586948736257998362976453064576870686135917527034796688987128042789890781996376318468963019499774541285202051861051391515377671074189613255341222896882523493367267983980533576538629052069209561441863922251011594838473733838732632988287614089241798537854712176117490481531295351957115786598925415100447226150421822759811769976868453847012341317637714592155958)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1392042666323261803760622304433748723240150407895707973882955890023210363004003042904833535430386055853381474729973855954716172853309,27585275504202649700521749582061631,3367343201196612512266693288001,4736722380526687740442578940262826287284,2604041738595193312588516746142694481842503591305447,249909548930010604531152761171725689065,37148398488913968902425997410136413202643840205031170557754796674773608435264524079192597509233579643925952276581652371622252119171377,11403613522520160696393471824678738887653432064973578410939107749792777543187809980367576085330322158495633110369625770933218668733112703,11403613522520160696393471824678738890660968565220159420274498515259523966721282745584043396259855568500550004525537857435919460866302423,779515908349007236158068068313077664638421193051435050365131763689454871006,173087277941543543428903856227975203693521302075162351673828,52940017907934303750938855273129019892601826399242719274447217395595671557635731046442213246829257581187009503198580273352886597350966779992021916562288467302295787089797631]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 364600807242298210183057138362570671939157998947574484040649355274370064445034590217610551917073989614243887157063317353086804435177597328627185358024581716472387623893521397246924318210804240561777094512478309371734681510783784727869382173687675997402805535151343037542462058737438603801032736424804929160272069406960982833233135586513723058592252056294979271596005299733159543340736535892805380726962003551217096564449277818601329003809025707578448335347873958061639332621271173440753480948571587871757017548044646315806451404873714964885618040470326407110205701513100605714389585597476502878257223483285276464470090221567396409141746888949922452275735706015524254274045800621245508540790331942039120531630508339800708553310586917923800589777172824126075310609367184812371668161282873457592055367197644918498244556806867340237828797036896324468910248374145023429512555339877499041124859170199344003419547857071766312316603368587088179412911286554018138768870341476334118349565497013867769469209955807921057777144317255214729058800592505283080107620944858816126357073410353254518501189154389783643289500127642314130844122520912714033658885915126332453974672386591906340477981278007849475249683965335689802526450865173275364576164509311025741210226850210609143767683446597877262287783961698852124540960943930598796329892586051080996685858126820697510868348402084049225517283976166641767348905254199329530902540457039188373526089397134547776824393577249848593018426839111582665772668387028221053774833538656006582548123807493421114070423609569911430552369913778318963330756009880326142900870808890231530500825634794256111498914360431468710852731283346495522568350480760912248890028354315963937739408313922158566673241156273910692028965896443171985898819763642906497638106987457464352523099140990716839849774351110013161017926757922536056230426137157521050637303807724036794848977385248008075083321618258644579446408599962371707166668762075057294495504339038407808815625059828897286597386994259926229998861538793137353457348108985247536658076590572724781576848729903218694588928718299786763837427721343239679425816953106004865239557277770217380157922846800120788155495025941731718808135823945552588497614849821062231429786639204676844900550027966061464442723719304754009687110241954479921467005001011090407933160305104080863318836853187033751082035935470037255973816269629609803012425973721942606048132681160707836836505420688611913487250381141341307374437767594609692688854796585238438130017913015664965751213075398471746658796133706309002068946722974185758390675332815784141973704115875658932079374196202642991202554330336126283441412739121350998406249520331930134233676751771468846520593199893022617473263122677874195100176840957993771560674979628856787485500)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2931567749430542671314674819685,11107018054345552216776988637405097132108653158,37078384138328070998413858046747239,297767842154857184857697456816582468203,90989004122527888791344183013264885447252287529581,218001829662727834747757170540064907886,367550365178822037176870511019734180463,572760915008339202055508137424527991,162052959838264197606868201504797179191132640232088420590201,38644596311985124464396510242582025389340390609068225097945077676202564455124025968837093837444990399788648496982625365865013058839162,24759336088985432971122859941136507914530386689324125003096791509579755148602009975567182860741358491850146254421664080843446287956288123,25168182871401711847056854583073510465104309954710741412005129746618864748165796307438165326767850497478075172825188805931059501372383868,1661572035295557980846883006701219156053158444517984446237058964292520355180622418899183456624962189099024466993373697446881782913956088878572157,24895618349790859263100858155115508764721694444452997139399570921926125015123272086190843682750189160392789227222838989205984025761653374,24577626407911531248485528989164506780941976349152295488026418959784595326573660494735635098062917600459955624020097536360062637549134463,25077328030864760985738189107087509898310104784624826654469943471721284837151621567022391445428630051782979857624405533689367676168807040,4823762012657854588928693650981648697779991069800276762197423839633132639152652214742491793520283377467870986693654064137433621121,4762839094574145278049285136193348518749405294218288605028150606675453746113386174216608623380089961417702439988825629242169598594,313496019315415352904121979961559028085971719909319364308553458660109095532490846621943195327300289635810009532569869575805481333832131203,4671454717448581311730172364010898250203526630845306369274240757201909544974405723933639308103640738011010706132587812158821212807,319665597566038468967782929989043940300620044800784200899851241076242648378410857875157745188315882446459771200253252275764505287814390408,38803229741923663077021279180273104057442953,10875190042583543014561960402068836732227026835387485416981495915146,233962301564917945434038917310013940363,4736712157835671195938823138435496551052,27585315107403574456169878897959565,25962742186043669650280709682012815,29858083932584272730123701480497810,20185907669662948196795862633269109125347330957764567700,36707051152466939866779939431479848227414679,313496024868201867162158244709880198274782308931380408016120719077030165310849114873327627764054981045515783898749989485188676648486150821,1038482426398829167846054,65442653266986685515460004389544,4199335635830786269336103494313,25962752021863400075068734161986218,34400789154372463027592879684166315,38803245692984348947674147368148183620690604,34400957528725801154438953674449581,16633566715928266136720855397868206,30506536734620435123429530490544815,244597423605440923148112684264132616880,244597423595527730689204753122020729521,32453885830527166577005508574847666,128285918017289500638190696432440451763,11107018054345552196965109353937325662500135604,362233209648263652449639572424784388789,2472506591164674526294786343505337370932452396212919,2521099870269095313569349841257825966923053602546360,2521099870236428206344939748764456560894065795769017,126764632968600560314,69017936546041208619382311559867,27423036036832064224478404014088893,4536115777825355249546074104511,26773998929514030035176186486006464,2836714115766487609950591877813553600766660,2858492186519260925880787717427088135922374,2967429076082324593615475382930757362557640,3010985219048204716938787332682023693624009,2814930727371564408624263551956179493167821,2923821084786264716932543426334345320833743,4199373110760162767775937897169,25962445012733657300760559179178706,4736722380605915902956699162668294382292,244597423595527730689330853911587103445,176312422495169856369608813530298891165692323077131309856706381514392750530651769871597570880996535191321076790820278466812572360404244608983077331672,32453915541088109462127916481749721,8533844848983805534306935515,21038361724779615293591056442429304984763866176245046789194072603764625045263263693553023049032986950737188603785312479357869972690541699783566046,323717199973948227302137829915133630325297797438919968990462325344187922430385040642786101525789385801750596586485859969516054904689500897,39143768241303996703086943908499962906227495161299245063711517910562673125739439323418579635127779489085202001842892912726768078660327,4823762012657864439881511591039719801786755475679704910298578565301801407152849973908208414266826444516683963986479960799930589932,4823762012657854588928693650981648697779991069800276762197423839639715461047118597637083215101427369544342766760883882626746786545,12848960475441717924639210811975569468245895325683843965682,38645640123739208926596236335020737849334645602135860831317765947943018544525610708979259856222635063509418429948998760329146116711162,323717205519965445938899423645062207880640501658954960139781286465747976456907179534179991659601700549753767738989685955430585446344794876,39516259085523539924378431489050935307511034004644264921732077026774803359935268511157569621644514768032042535808360821010644183655166,319628721051660031845199102657689329251141577022954090082377107313448800321418419110285752161101355864958174180551323217817382043848385279,2568159390242981373401249270688964178328989477304925215519355571612110902387689649846764838831572057198614290529090941114622308207118824612610,39027224729773796916250095362472536683832585667969551693605512047638734405755537840325678238814827116938700958763454488073579054342922,4777731363459241833175313984304845675872713178503393950653089219309285376241301365216742207437690327603779895286915403881149211403,104664517453341606433042784339663149224098150566648382679524108,69691375927707477293315879183121,169927331318535662058610930515632544616982273327054014152277036267330939124301516927180194329408077026929465841675314458169287445,38803182552382463664963701317319327689646871,4824311515542883540041905410738676738235632900987180558557000637655857518114015523616988544318905065100071772394056101922848482072,323717188875822737962452339915725414498005199883734610314967853735524305852627846039831538764606161439788538248856243023379319916716991260,66314163054643593228988987843357,362234426345247027546482342635132527391,323717188881915608255321140782834353563909390617262968960144461014445504987336681514386216803621051677785920885566733790411030205575570211,2967427747260402916223941404964564476470053,323717222155306524087755168988070840364014814028576892825185457323646803176478682644989411711444071045970400815941936281707954372419363626,367550121552175152984178522314863321899,4823762012657854588928693650981648697779991069800276762197423839633132638784853284934678467514280090951796782625156674813369099079,27098557110554701905088856520336200,245251327817541055082158119736274232139,3609974257230173848827029964329683891127072949500935670244523891027836176729410959767756430851652299673871211968197125737216259913697519387785460259599072938776005979503680091693919,2967430405716394486055687212578685037159265,24309140885626566414948165253199162035877815138,281815159173340778526134768151724008291,21449920371958670109849767653397240720168347400220970809292123044081155000139393916959508271805325336800533020796171417408862948247091279185421156,2967432401262328468137103725624361966478181,1457892661176093573916767069530918116620404398710843060388227787807235126898742133435316088942947186556439773734296087545017627161859844616182653027197813,11943057498752192050962772911386197442659977317933569960243003046704619749189376001646770558906003684791858123671804272455818916473217338212463990001201423290,323717188881915608194795964274944444428744980638025242073653900868580140702417158787929334124422251004471459167358644795468537235868066751,36957514925256699994883295451433639866377152,8207183557138646914501288897,169927083291413792299546540292817460303274638563440978220849507046518475358409359042428823671652054885759188573998420515597951938,2472506591164683164654126553410762443638145026204611,38640094784350977387487460132701421761911327283593445884519311385397707830989465312179610961495295549118961786576649764965154600100804,3010979238090566973903397581733790868415429,8262797686615782008771683270,4716808445355342687607065369464410605704073819334119775166921941748095977499546572748013889453488724273834244007200614725359608775,1392042666405924066755071864072362566780527870493433393217126009612578080904964434989689445472167284939038696870333246794198516081608,39516258407693144792503858498947521758836404472894701270307895832426632688330249431336841974558234033799915263282228971286781992477641,302755929603255983960937493284728164610081924042,13560244974684843428183712231067899646734812616684136932299,24309168112203766376270893918418161478978872268,37212286064125713933346910029256391810720717,302755929603255983960937493284728164610081924046,80553703991697422128367353965500521416641949215252187879416783,169927331318535662058610930515632544616982273327054014152277036252520594565828747091085035504145094597568741135776726426801251280,1306768704122854888639664112294819783943147,801575307695929652516484704918679588624212703168456602669273858718985085378643213332978088905136802314247073209327061125056475419585195058302221612747415679410480127]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 22562004204068409820973772412923890611472515190795068785711039717367660117601388314826809454982040209212845721158525167341267698163959872339721342436126768035854791483597869954585164579855567694305178464683274234718829752580161822607251369515726718203891445290204857557366143850497785801181798848017475781600312491899924649006889848011449817915501838144765410381145498252695608085635029772280421621678208041582090759403646373017575260250553264232179070841718118930516259095101678624631578027601667894097355555573275372936581897946387501031556713034317992573279488743632969210188467030891000832721353840816344259018950327313569360977660561709555196788479441919919344224360197589045053914490825476376046843390420849358323891983533735980453928847513612452853625871158275581197866255939835215895778266403299534282717197428339544991554641506244823912015684619730921991607011674771104748042999717000600277692997429851344591281055172520566021774647713015345742480465398147654943627751536196064763451727937581999341116109719406702847782469887613490064386166887677449136116409416500583243510314963200314793469630247566492263096671614083236572805400741059195320535789017357725229956926257153308830308566525202313168792137374239865739010580543974934334305094209038684585355191024017505554210869160363484936149672942930890402828019464663175789999817529288385396842203480616433887360848674097617588524742043647827733247678421461547445907414492617312381965050983659546845063472082252933364948713187886212981481277340580599207345574465150427143769762343326936924634416886043513004952246283909917906503512425558333167780297806857755821928490571246744073991586035319539064380745747621862089535730209058045080189245324536274683014035174072355066306043855152845267432695608172841368318714925005061565983691504849882390352291682700052396061493550824453672906823366063004807477184457962401058587559589690952179001424498671480213942928238655292156237540673315115756176306203117382887598434197983051867345789857477748595806091024180881959982069913788542915160160162636155714543410490374628201943964329840692456157497615740010754255866871823637569699565914654107752705994772055994066049833432066458114272652898089808392709886935357880619657910972282333949575204743942585730018677115771391026724360174742658548194296405652567632329244103079246190504167860821052598160031519455262447314770361411372431004957978653157551170701616006958862120714489243414864543598006826065754243463512346659495206456234149399302102504219382423694145306255195771174966171137453097760101220826212063007581402704809507102614408132563952798577530975061225543122621496648697796889353294552887610710434168796301233630805010482117528992728843724067334150268237778171477118304262803348697755771112582162126490889592359843432742428465789407077756720152584082583032258762391548125421897971958349570055741794749597406266691113273161841549174326164708052886915189515160517100752962184797006666564772209476055932644706195735905142577905695728031423371457793150865421570332236047139059746565746201939931553086830459102345394786606567899456564351985076947771704014646464337821694469863436749267858646569773295627042425374830320586840463822288117569833797537162069008018413060322221455944607446721370487390640650724703626079908161258864)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2651891211320652662331768524561586430606398670250364210349627227615465412547056214272950939657131126593332909899342225688591354467024118064202,30506001939687760614737651921855630,323717188875822242140191607921390928955094522624441280396667261225009352251126522400132882668945466970414945639829682525175907993012774043,36348613619257083251618719209006236,135573316771,40891863462119040783928672781083834,36348613544294089912403003083105467,196734181878692968323995854476166866154,1457899354204985451404111151675378793168963923705260934086375229842243908519445908083688958086113522702489441128450002333468264203771201646608939099465033,356910374003039002802229510626361910630,801488646235518789771233436447113994354904596092040447263296145741307808420217906985048054818460405506814693501562078922675950556825122275124413807694425498476193279]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 16732862965572103466075126162705836524198547775631983283534641106173799626037684434460724695372810178261896702964236128151512663383288477881439742599484269862074125657690098835252056013150855380837205689236488856376189002605964684026928910651362823443783682030560489000542954312203213095337911239867889834021643192266648969196520104944271670061909876324724156941004901664496517627097848862577461828423399270280075073334055413539841437097979786160144851609889866741040721305489248078926218660090885200945700306795822971193138793463304483682141499371614123016792524778275302702802463921414259158257276940788166659888655864540891938572432777254190756166453483036693542833731228955168940043941323953336859002808861272033695126013516406076058312880955005516410851796525968088516650028261924046412939405529938895854508189598964809632028993242525079491404638874326965787484107419067598623496563433454177350960642037261863190847510789101121118201085219762209691687427675072574753126461046802815159034876460375051273271532695265061857858547159838131552308943096843169823262569820415283873933769195003962552143181740729473125803478621941574447081030818454248612371065385905357666080354436115358789266507324491587513233816320950816592381460758324725819437436443315095624232947849843488764317307852740634675189479200592039793750538114855239372376197611520332221525398770591287373252090949658893093879995146177204048792721875998683661711545357861173284198848426108254205004502019191645762523021630836753163158576668380874090677796059179620558498067404898401422379217606855121507477367962161695668011403514880613702043424476643037978763350877267180519783678180148928952668017189956961244455483526107314885778358539171689784960827778910339820999669220573847478985162550771117414595190075476812082288013472443120259233702480907810424045954435385643842783431392399140516540612607863031909017740916425227323578645187565884848357758621295176894015621044212377131757055828799492468850683891573250572333000401861015211500367013009296665029173833348336012976654976737911743304141715588904316673534316904755858505493485521762125874444472808483422393654770555254946682885655514391050024749488624669054249753636317544754660441568773504553803356883628894923764439714981159336362843829261679394929347684348646246284119506497322059532800801655176645406912648946013727520110625506714107698547123312365313842552702897733805219472375038653702221033766802291329441193849023029299369437068455012216557288509682227541653691195931246127401501631243532928583593382896968905551535522210321655912419912021754994407091857147294624243857856120699802239642293108697237021553970126603415201541431982998526687131151856999875444947885754097412249874242228301757926777952013225803412611378592037407821006712300008619893235965871071177033269922514)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2836760639152245844195496123545464522581534,2836760638908837119491572415513380980696654,36429624334420296099530252088911439,4823762012657854588928693650981648697779991069800276762197423839633132638539636038733042869257341689985172629535582576272130287185,11403613522520160555147126955290356461581175414778255757804701454214678233070114936052811983923242582723187273586658562001899285762909779,168395046260724128304194665638126067747372791353556733078821214104191423810367588804620970875719693854697831972851277432543031820028108850862244341335,168444725962263141399314386837831171944895715802450172950441299763078576526189826558594007164012821642454849329349874595015644313500795454807485818461,313496019321508636356971274734409334596643536762654526867534268373327584393512300010528212879964663109435563416629760494028454914468980327,38268557045338788196303952632026248545650844715493086463446467121595348575743511478692254391077340845653911364307821686340072062953073,2003742097826665192208820650085011256944243,1411860580778568654154683502264188816699076791010779790404534674828959698334071835812645692042133118070932550036257718956717944798590044457223079287957112,4671454717448582543494134842776641668170269130309214656182430068554119699162821661078447305166694796017055692660618152596757128825,4671454717478858060005289450741376575607216979566692800844373956137604469107308967544621474370240232850652889716122945378809128570,373681307298910036470565037534944860612006556758654513861051608902960659008938722986492754255932966321027251089985414023918757500,38268557045999965208057236554818303974894803396503100351369787210732189282355331339885685764137867580306082338071803349852505883387522,362233777308130038105880238570134939268,38803199170247925010986973952662101699307147,212686621748633803851247359682208081548,4480842340950062299950331508954218210957,172346615937648970896308527891690846344648334795978236518503148604526859274320136555598022358886046332044198614233274721986441590900289840536149403282,36348613544294089912403001204057747,11403613522520160555153284721542651839935226550654065241173135007535198024456892447219091042748976929498744360459657545856352108813592214,271178820010007230717133407032022148759,39516260439448906974963308550422632797929748737665400407688145320525876030127664199883909968319892520600781501107618843940218623600280,32453885830529675334199533073835676,23684627392141364496916421573298886450733721247,16414655265396122443637822035443348663552091808,317876188718921790901635131130987255892928800417,4437086614293694133112160036514,36348613544294975410179332883523235,69691372300930018442830211557028,39394260941813016041046072713580395958489996849105681880889001920461725533324415342839915373016148249013623169722133200015069391464101,11403657894035491632389876749028875741512029835486849114564989337185682215109926392747634917947999753478959693708551795794758212964689574,23417018484317302098922030930371318319526553255,4823762012657854588928693664422304902201709530382653963660631815481764475949199304240190777516749638871366375391826550167517111976,39516260439366164006807562142573486158626123573217055632580014121722056108584753643225872364088507933232127331463892762017930185647785,8589247504806682855256204970,39394261618982224070556981264948639624559830773327728992424575925187320102391095024051810225145403180585301605892248205128513905338028,11449101955738576530501506941612661855003141473529786652694525933424148843873981323320154813953058557544548039564072049902371012318701229,69691377136633296910143003403950,69691375925493147428529279968943,94535371519145407033946400935176720664505763027703491362235469459255056625159859957794827565514758502900842831424216333194619625994102875824,38313243082525767351176026633343068502337201,11403657894035491632389876749028875741512029835486849114564992050952210945451890866372177110718282007113405330564767889769476509577356978,11403613522520160555154516034181207120317856474003115979449956961820740392552871670845995627590956776842377309259393265535284020819109555,1392042666323261786517885258078760634804425839111708493585199493170696586981479726767438923201177143639419564207169718084814780868276,11539962343646340756675898934956155559750653664079329698503409661740367653931348154607983036192761622747872004514182633346532608386901685,38313239094111395236626066630860337257162422,23060206526582506969725258947400394735022319287,6344161390467802516865752403648247363040306878242381834153434855552976603999084662505435045535845066361727259165742776254032479880121545740708325048,7992450722572424995882826328264209460205833395712979947621389842963477671712920336436105643039112438593348285328412476252496871036748241306556409529,306399670689087879522544772582018335728218540012522613679103119868099623822071226540577705411955414679052157593330037395291668186784704186,39516259762444851965592996815812210733068578788930660277156045574241689747593223417243054239094756442963675647530491648394011282089659,1408686809527060494332706942188392887480642840679041912589005670753495301225637062827258283046679083714067247955831617734713247114940,570911791224741243513593725497484990,21452970071042517797733415842862156245497912067602735544985933545151639253600251104304789758879123052437819214488679736641463407111326826502399683,11539962343645679569573535270407314534241426150842711347929134455144200451220891554146550877181388337955428725228948685244259169193797316,1392042666984348039446539388155288461309202530343287490810872408053587710130573986688173185507516749689709370754030984874962853144262,32453598578868994207128212440458953,11403630167338550424241280964887034310674995471116095356399234916193474219819000163886631209145775770096517111080829295266969232945030993,93418810912003834317837623814792139777236778344969640371969253676448303015442637860279442233983831306018327532616607636134100050814825506725,93418538330837405075384573664354585073049562899383053159622532449740645258273571484922930729791533587850067310946319842190451535097641412526,11403630167338550424241280964887034310674995471116095356399234916303956104298047288262061227141950772399989198682702680164649914626844665,417554255332167786072669423485700855611737111424346985005047940910651511287618319001599]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1317989068748510633098812447109633274350296422599107442344501133047496670124313818212008867341133516275183829716397921054242920178647155283944805177904735019061924480659963801285487433969742265525759996155109365781782751041310094330191243222507988844293148600836080380745582918582254932842623998279045535783730216714539343894071777231663346695615568357517515350348930975717450716531274194937086336525606117701555473086376818490969868499365400797177192352617998564955445975368280046650867488293141347006864480787656466891324841455621644844694847012208366620434648038905334852093003278227815775180200020064370215475275850032577735652669592110370812551521394541172540327900852658227311071590834455363206390452343013259491424828513520724759485357992145265520294957083707923513864401535064760277061919220451267664373129754589879419544431109622133423228387412288517806440167282649110644415371368164372860756832013121568535684201258643573593011314767166973419952778118176887674182766895299059856656495625756692593134670325320861232846125307823877678090238955592833424096473030610039193970198139259370663694431050381743222561165745219744251430299090601456349279116517783477643825059520857324402149873697326552239841240278432565969405050088371969023696319024999500473696472934453045941944182043606895805556528812065818931860834657387965067241551257028969969112922101076077217004514293696709649721902752497589426943456719649526092962220724593311343604551811244607824794911270025076130360711133457086262126449177666900540963153324001062261352399132718637113126332211124705533586817908033415895450585701968956516385144688033604914549758239568700780705085083337022361751934130825399687061257706702290985183609656245412883694129653614200492756821186774683990846558750599661630554106029010640856456026315696522271892247175021535807144086157651239892140559976036662580320396734150190846445428429381121278682236349341364733008426485477462179026354669542567391560670416781290319610330576036741903596039356556078853221418503182680923310339934838755603773983936547059760811488436689966975172562126017773795055187415391655552458615583874210211470774347796751391010877062327833862821015043655782169887288786023592259293151126047782562362211899097919111194053091343213600622932861151159925764254934977443570031877159591600039116979662884381611874962712926595738490237564705354870032450194602559583065758613539857228874027156541355908419703346996557561687636611357670892323806928032263466295983806035972764303069159942415596637421845867483857775326150204846504196308122883942721422227660684626109013224592341229468625230399229884427476545819864424575191526484654030505687570293079610622624017191685475771621392443486334227021608301597572391796781525549008166551006124854991595118054094574487137550222093323827030538572340442385011541472264851310050059344134298775399525681876570945468298650538612807052511444981066056198637314613212696789215795528113997583432837663613566285726093324747046326174601750150930369951900835001079391599595228)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [4437086614293658086717048531334,20743082436344685309889029603959050856565218911993898211947880401919017801539664039595335897647779828488631004281025354377607,166629028428035873273056884594366516888205611084170,32453885830527166577025303810976139,36467485718960014197544119315421877848091021,4671454717448582543494134842776641668170269130309214656182430068554119699162821661078447305166694796017055692660618152596757129614,32453885830527166577005508570687887,281815159173340778526170805745641302416,265862476152238097264488883459977357713,21724292803093359189553372322544256848031041619507967406922587624112940301169880545514308440213977177088607469854400994688138769913930965609195933,21724292802729867735961187660903848747498114557599124659692155334314643688376993093076211272539592169109478596902603105288932825164599202850908593,39516338285317048746482574720144799477659084505665891094940702511290171651038161860642384789299713232110763371732895162903033907620294,242262116974744231185239099612547381525474382680755988181127135457240970067915229681847394961401498131532228344279393649636853488512370229521231629859131557855925613079574267908363611384319]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 22488323852769229704983919444589208696383365322293444514575604560809901129070475852545272429378748976579740590772137118411991236089009132220274509376535041736595030061705548517215181266599168625384664339508739143236457531912910598917954892010132758804500445616323276903456442834706746775527511891003926352952209676898220025785188595099591869509895566790210558643444915961149904179472670800025957611212794499157391922318729743031165114371408015775535569469668604508951882539804097072432966264766187969024668235097074333190707072722124114360786299649375477939396321499123616064016456621404938796622325191465767074728241014787235617479080438457156204682321722045830669229555076934714703353706561930936399853078780621112696680265350357170267837786928039704861669975266070503485128769447991693870959047998737934711354313233992520598443734334705729811837557874788690087852666985664567502635620354370823510697977347107878262687675710614612299905394104454128242301868688998345208417502293996817470492171957990834861306699011087579279199296730947072629377391711614178952729882782683569401256113155934459718390735018987434862595459075858309157597165782825561225603987329130550939432245005332835933315501679257883838069850851450568151776635823358188218046830368481861381350812782869197005726266688878651879022421899274177600572093282322708954698186657706065188409133862721751814096250618555944053032119265016675031738349380403392183792962569912574475522326420358882069214628949649240421033240274951283136478036357803445975917471178388095231655842989989763505003364963515953035252946684328625285057805012829333697517144885953830869762365143100513002556132571876192518659935817717807733164959481792025423836111675897525494324785548213651339826744528383687584118799046895404203166727300680143360211426766185475815521649078741798632672104500728964447323581403821806883892661612179256833640459475985104457288427805033197856246960271767268164760277665249560336331918604039423069143073858693693898651108546391146380805384240332285693414414302579484131370194939324960355483398602621368073016642621662166791135602846085979329666385281378652878595482903746130338640417019184452359587499016077603076772542820419971350972476702370692842413519659115892702894095669382710093296584999745165084811874142270304330228782945078187066107726741712090947156016456308781508560203984013275455945141525432282904975349280144758884142170026844455339814130408230997063831130200242864091110896945126022248347593174854013747383023806299952601398760432384071299918218598584300462045816675161904513067336013444164835178868862383568935825362032786771158216720336314340600562740207304924327452192349779506077679944728904521131711801333874802218970962126012439738053551824512434460948339166846269264721745300062309511681840777393640740130993608097373917257871371679747276992)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [32453885830527166613062892896103234,588838136310773265250084674192095788303221566137729096947927714798966386540482914884404645795695392748694561210259598045457296,24544234952197304969755969372621609429699618642344541136069386932851742996386642304377506034093432720669512845399033812986769,25701082897580240017921821161678958749399326837532033269817522324581953131050187159571587152362934469152797466442824690019218,26527402858568050766611715296719922549184832691237384793923333318674960370095576341853073665412578575212286481474103887899539,27188458827358299365563630604752693589013237374201666013207982113949366161331887687678262875852293860059877693499127246203796,27518986811753423665039588258769079108927439715683806622850306511586569056950043360590857481072151502483673299511638925355925,28180042780543672263991503566801850148755844398648087842134955306860974848186354706416046691511866787331264511536662283660182,29171626733729045162419376528851006708498451423094509671061928499772583535040821725153830507171439714602651329574197321116567,30493738671309542360323207144916548788155260789023072109631226090321395117513444416804208928050870284297833753624244037725080,31154794640099790959275122452949319827983665471987353328915874885595800908749755762629398138490585569145424965649267396029337,35537247881445889757286355971550106,4722653366777495269352516043917138963358,11403613522520160555147126955290356461581175414778255757804710500913806523461152628839242368402803770829549595743373528877468067542707103,368880972378460000182699468181652745122,21038361724779576474183004564875971523728136966866894261985857624289983153935661711246966045955214275507726410993968638784087122666394690139564964,4671454717448591162682990304068969354210291036724734517375395482870578312852003839830084820181516042887798948735914579046630009765,1365033770605917705623371210790272931129223180317731751,765283548991366391953533042833314612291772325870497555807732709189570580433767839904989852810534467817566371695678325714784660313265198921264041,38645640124400396028959900883861763358562158838754211405592972433695777780216896424619122283368030562927327542762554235621246368852917,2508988903364425128075328211648646807763728261765180938880933587494692078878165150035607259845322442825096404334347758879744097224769878993861,774433763484839174422088916460967695683631210722947001239432965765744214244875149728182066645817614166255529605652580698951860009829326286597062,93418401976485155267765264017738600133272988997863471167936114312930067364986591335736766080581085762850927601908240397779538180583433808876,4717485366667383902172392130739836163248858105729475199135469422129267313588245325402234042030241975154878902114212826675631205358,316585083893671599526676368056489884461749416772696971930155137741034086976413662480588955986066344912338684967728526905188911958743690225,39017177862751398117779743835695911065595128170236220252390609769790957274825832299901123289925135567411214649031094891965137335462898,4594962609187924065848248339888357560954208206464587602210579566897861478251749992986688955775480210371831681587739071065704475636,4594962609187924065848248339887810247642902268170143460828375475803117501323253846206794975809113082580987724545183972774436252664,801689644462431022896563836642779169488392885587567488872342146442707160421129788073292918370546705898312523507854528365574966638384966651623373030129802480348933119]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 107185557330613623055824714881251183626091663839277457019195777830323013954900493772168207134321386826290393021189169515228271817568997345713049415216496378827094213529523603566693209892885440612934982623854623456257391441363022024984215547381918525503466221130354723799808273099423508404290181710253856785999460307130080538643563734934941549345094395579877840429460479147658103220035297766571795535339237446173345940672095961349140545819111190391865751638542717309640752587560303295616078712143539273328806527361251626010296202726763158112239530856389386510101684995994828275691129949156006118501561387406060822551642048886305867492199775244001212987498552429513538946798407133279453926082789740352849619415927665732270206022572530338352178103083546729543975160775394899896830934200686119379827967898987312370915046097379299117441308712174231604646396431898550609069574380543288698950690808780367318721906011239964275401293213503815373967793996997411017257894731903145740065127541926918783388975017414663686229989767518683523106032318433192398280582627262698859601313720258659841603009227908615581743892729699771366156817433036160825646275097635155329749491558723155264416532821208942419297516123595060925476450022119074090662830350731511938447042973800458752519221113186370790100911618698557078430818662129197432301819033826492754932226102873434586577726363833445928318314570486954886491686400723769205025125187996720502448528508003279810074178620041991948188872150289799657726642989234876366315292232921413317947356927693344367336401123642400258008150020921324508441594765513449568315184113249762911160530525348116942129405445527407466303093455265977918619806669575384057062267289712256921143967271500180041163947078772361499882097629012262883547761204817901710331333155889249036889604256954321432734534334061300988781702642719024495075125963557583570447263447498714013371963631080221531798715492640141050549509526262003361985816011963987299770017401904660776822647614824229372701103425701580961355278343797952339189647004313335863225100470134007397903732047346827039800530381392768273401630387887279811440535376452822977449446525297820251507368206380677752248200395761590782538874659402285453212175557964205228247594178441085960362960933852004094385448075892473893488527930170664188493330630573060296910171321132488816929056037094903314146798488322082753413621272574389187583732422385274170068241099002435931949559973585787109622849689042899258745460934002730739749336316002259863173216756081423382124271890970863472175056194470384217659698756955515446143648914304828644458556071839264432845526738704873910916972957010646382076400971086355595324363827547801925163376026493038527160293243397427750359970790791258954195327704330234089985113333502720338645596963191384253327601915663409948724105885666282300118580824064218776492429140659014345409407383341402908577079183628030767166777421453643927523402175778584)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [93418401976485155267825795352012448729643880235033526103654002948980282484266274435879332268427498935723131974314807136569662595094787763236,11403613522520160555147126955290356461581175414778255757804701454215082633915626752973931186657770754898649463305256911914082824374824045,1392042666323261786516983270909467341501608326999298798565574183280994585051300830649566394227943393949747819288253194552797804211312,560908521629385261944366252427711211870471468282488215433151303198622741860748760523290401654617421963883832502202361157102728,564544329457731629238601786621891452589527694038791762139216871572631973712548472925328942312035856030545584168339989627776137,50423664686732885939457368752599036137698493070116776888249496,6155187607643023880444240262100318192939438963336244112622,93418401976485155267825795352012448729643880235033526103654047433951591242692989033627373486753580274551548545370615111689440175461096336873,169927083291413792299546540292817460303274638563440978220849507031708130334057944783103451905451576202704472048003139340414856682,11403663439375375696280327900191743011245951258452350110405068419814964975150260145929398628296753025601748825496810345472232705321184749,1408686809527151297489704703409724799057749337482156182717259381718045817782083326258886633980532493387876762757773960136516837322239]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 20686428097831418930976844701123347043572314474762574606356954662125010915166947752673252735553703651659272531902646944888805083529514260574842626744096421976215086318393144560212140550915798275497739424270427146477710949740830463379892106677549516304823263625140025706535803465951532807186437864483553251001657958584148286357939260112775454630694141785402085485672801185132178890263217851554519664897105670224706147811909256794200388285304072405467667161219268837222626150864403661521711020169271586503667316776150366872175315770441298024296363024266420341839639379984740891559403983462518597043588544906279013204184207595563802035010428639610789062869332114261376604086406063267315957208265673184908436068820529209070201801298716674446462224797689796037670713921677083010862442232826574373516826962759593080278764270329300490533785041766417495308481230184443102981098834450246833679789465807719229398349312237720057622159464099626738594642089007950010990331314458287796210511360323574739585913577638560537764565170410697192824171584906580948156751115239846809242227430324601070587716771483700071326105224904365589906427700816546521069383721458326229770936910202599576760767073086261216981829082885159799153118436782450686071394566561038055787594358190145851047632496822306036740766389312628852505063307525620152841056875243611611387043670248913681034734752238318589912594045386086865860196104524033721186671457479431450922304574334299384726598569786826258651138240175729385319483071965059044796922942092567138784864223413506342460042491031418182386741270445487924387257652797932798675154049400538668932018333998023465520599460485128884145081882224717164565906635816736174658452532203676482186409383959303088780102835499484207929563877462947874015032563745624267194398072571142708997170565027569500300236824623905696938597750564398927984123857597600217651792224332328189160683170778572283556876591685111953935017708895237648758891706041672716351921730295845132213685038265344179784782966523140126368688822184288932555921359437175055656856239997819512238501804635270595789436520789522656746495371857064882432231521241800814589032919429620792309786242630190519591534575344035831296784791461282604434363359690876219900060745407553199885814729280260141826975274706155435514909815365802349111567776117556235490925423024564805759109389955607676222694191414239431726230515062270092536012753637419892573687897924816270405653931370587104193814517751779411688243011815847152214209628596206470918783384727663819455796675727453695000755708174368568970627294768517545993219768914866182478565945207241145378905330673748391716133786020677651037664102202951068866029710603122781166257800307644424118716350133716609181485356085526715083240676188040224569667338812680133444086722604529144604644471137206707537264015037)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [24487481494388655293244004583886512835168153375,20839580149284599877990463469089301179629110883984104668032013679011063939770696739071446011079990695923186357661106557408473581383380253578211108,765283548991366391953533042833314612291772325870497555809723155668979566539339231558911092476870345714582625745592210503429349851541808575786792,4671454717448582543494134842776641668170269130309214656182430068554119699162821661078447305166694796017055692660618152596757131049,11403613522520160555147126955290356461581175414778255757804710500913806505357991027812651366108931950019082896409861044926956648326606636,765283548991366391953533042833314612291772325870497555810220478905391162874614199629187937566654428667927821690483352991961537467164904791322413,93418401976485155267765264017738600133272988997863471168239804553880757132921014022878854090697442559857110497639154810389687240759426789166,765283548991366391953533042833314612291772325870497555810220478905389353181494613809870079414352688701805585376052878455098716481219092642115376,765283548991366391953533042833314612291772325870497555810220478964683950453120956337462419869314430988333834907612286679517145243504732876681012,93418401976485155267765264017738600133272988997863471168239804561118646133785665429212991731721642033814266700665367447838045651994144780085,93418401976485155267765264017738600133272988997863471168239804544833284941597127834566543223975104002262361878314183671111586804975133634358,11403613522520160555147126955290356461581175414778255757834362324003422845108048075036602265474629706505973039555839872277692033437642551,11403613522520160555147126955290356461581175414778255757804710500913806546499020072015716693783076363416370910212249025119098227266793272,93418401976485155267765264017738600133272988997863471167936121727242502197764098522953874987294822460383202401108204908370296246599044673337,11403613522520160555147126955290356461581175414778255757804717737919383837620205000990233116077140287375585878421685434378236853827514170,93418401976485155267765264017738600133272988997863471168239804561118646133785665428673535341673755763853520637898017149163479169381024509756,4564356874791852995617155807134907805376951300851282165463676418428957273159561595517672401421775766913677732790517878968245399357,39022723202800826849862565212905222742229514281005322459816157656659366278078461509352558802598193545548572747453305121389986854317886,93418401976485155267765264017738600133272988997863471167936151370017346950710126957052462458564643904154919022857418490767955484901583728447,93418401976485155267765264017738600133272988997863471167936210655567036456602183825470361660338804563168970725355563804988369576494375219008,93418401976485155267765264017738600133272988997863471167936114312930067702023774895695891361088781389441952112345373048632749383510470537025,765283548991366391953533042833314612291772325870497555807733255565196519251352860648593774346759094951294596977739733763371956621593598775897922,93418401976485155267765264017738600133272988997863471168239804561118094047997815517871820150538803786755590929042399145650405602262970904387,4809430484629446253830898845239551029358055683168971624029683908625435369347494918911117710002696634322867646620160801104061378372,37148398488913968902423892693949383636498826746090918103028828638719128423378591468755951175772419307717913172596083967784585303011141,306399659598408441852182970603831124041361518610702351823484847101359856609735372050955791667129490886610808380648946237338331855867457350,3022379893674979610732770897150398427583302057707430256043596725533751291957075767024307044332230599062590299847614932025246440599367,3022379893674979610732770897152642273921223015317683348390872320562952837183296020254960890477407520927787843608396469082363021864776,37897019306326588914510064853931816938996962428400597501825377600190434616718739342721123311214595650451593790439752047221055917502281,3066742608780912648486025524098931613176206008523696413593599993852786778108186030223600480975073754177346102983778926231626608389963,1392042666323261786516983270909467341501608326999298798560146208242112284865747680784940521325894891275984276722623234536413010702156,25122755451133814900920021185584944110155804687477433264179910647611138810233361249398928908667506310485992886294100070399555764150710095,24759352733128636769839294553251645574904109778013726861747588274563802870124237016390086410131879589708647812453909656690878536594075473,3039015911839704499890241382255256929803920680159685155494619603017439019803909520762546890768855436531174647113383353456220285546322,3000198536122013091856143583677253757955810561104423723442232888888834321494630762039987249083397482437811170159923703450614647336788,4565710882679927622309959067664585928659279830743163754471076200323878074821461370231758845222058913745866811490548133061892091733,38141014239409220622154017540953435621788323842773866795512121740929031785839250452551287314732731124075441136319628860237450664062806,11403613522520160555147126955290356461581175414778255757804701454215028714022292451685359462895456954602431209406429916737206581192666967,39022723879970034879373473764273466408299348205227369571351731661384960847145141190564453654727448477120251183623420126503431368191832,93418401976485155267765264017738600133272988997863471167936114312930067702023774895695876394581041251313849993426702983867935616160051081049,11403613522520160555147126955290356461581175414778255757819540936580911565778075198400842000442548628362258247840261771680030618376318810,11403613522520160555147126955290356461581175414778255757819540936581046372093830915395704251706745947268113744143948487825201288030826331,2459494093594791481256481456394490496798282154467548557106325973774418033971055804204990769252750483328249764246294046452621195669842272825180,319674181751412210759074555306693815141672683959753686114869668090704497136347906696487473991848761212538659289507080666952668150860197725,37148398488913968902423892877429272915704547674956589727195783902444327556841081379736410668965633140425370942511463036312759633555294,1685959578875397827955920490572077707967697151466314391550577949593826087196177039111905865932749294784258565073348283770556483470392653366013793,13811380870147349861455437609496645677836109004111101398367324196063413402548664903096911249683858877101160747206431061241210514285968816435431059299,202828481290885522197272116958061695869261268548409075780514989480809841406796336925476634526112104166604191245654204645884044698163366440805,20562100337190324877845994487033780064903896668254183485990659785412403742528251912783518622353791080286394900999389241741413565398495883478282087,310488127422571230611522917023384629436379956985497381584192396427014677804506697859576596786887604156722805022454108867282992164358958952,11403613522520160555147126955290356461581175414778255757819540936581046372093830645658529396216925956596160343114848460351276791854378857,93418401976485155267765264017738600133272988997863471168239804553880757186840907356836836719214420237812805036747599052055863748668514479978,11403613522520160555147126955290356461581175414778255757834362324003422845108048271196031496308403576374392514795415375476299672938721131,765283548991366391953533042833314612291772325870497555810220478905391162322407082141828534423438815960492745319669315303923009588578347473022828,11403613522520160555147126955290356461581175414778255757841774827186726491459841954950674541678488544101495379975319809608826648818462573,93418401976485155267765264017738600133272988997863471167936114314739539763484105959373534819484761418997344165507550501700677648409274986350,1392042666323261786516983270909467341501608326999298798560144220485241227049647928956514190931866972162484062702886071715759254515567,11403613522520160555147126955290356461581175414778255757834362324003288038786065105303346955986000358886132399518491840458384725619355504,313496019315415848696098572648008242022452744487599235612065681871023680348721135637794422195133131796048116207025605438187469238545002353,11403613522520160555147126955290356461581175414778255757841773015726719353222305594822141518720382453485444309724336753560858426299494258,306363914333264627628326502008064843095395602980218979625525549235106594144469625080970161632600225030767793936482858731893526669404778356,1392042666323261786516983325991514434255404981078048453152361749940671697445461372627660357607383881923494840017687129396092923391861,172346262302071368904271897577174222856980862659126485420853771788143488700861075798152253183921260269152339193482594582362985735642116354213048070006,21038361724779576474183004564875971523728136966866894261985857624289983153935661711246966045955214275507726410993968638784087122666394690139565943,765283548991366391953533042833314612291772325870497555810220721813119578643574008736979280484928661954124947701387278198746715927624982915559288,93418401976485155267765264017738600133272988997863471167936121727242502197764098522953874987294911685144061848534510086708717426268654645113,20562100337190324877845994487035012580326583087608213787387290485442408685645129422721547446846066614672255573256795429136558226819627679706361722,45615393957386479061348269816166186324230017911831005000767567282223427592044066452555412116859357425186482728696653358935932,2618770760625307348190734737859656207684667815986852097084243653908897450303617677267470932490172085277880731237532837094326107037614316040062,2593465007256957743322532807118765133510651222201933594051830910605726644098908225099661226191123206883668930554048427879620695439137329753984,313496019315415766064102473867300350733657118249069200092259397809546565863533187743056977113943861299090315288768124896188989581314600833,2967419107278430314271948121839390065536898,11676239057757874995839385197124618336608358093715270178896802362001268523684197678314094384344832522680973545481776374573198588376100768,1392042666323261786518787098435029377777284566609218476072863906000832853837409521597350669615586944747467283649188756165048911638437,38268557045338778105693572226171067659813440346294986785981353179385154478540974766832158730186603026513929365734479051505054945226681,174044490460766190250378762288471441192708135422183342100255526546774979838860843915516182412265556296686781532807132588478898987034220564608704425922,39021679390385555285299174571625484773007746051319336152168262899166152952985591053570530356675153382409893701673376251633753544306627,2568159390231886632518439507132483518647932882842412938134042065887424995470868395186805457216085484877141267017776394755763970531593285644231,65442653266986685515460004392904,169927083291413792299436438920781850934812496072283660773593653338753591064224352643377864014122428367218175202436093835231735753,93418401976485155267765264017738600133272988997863471167936188424390970745697423788525340226516184616345785071865973768035268958866355892171,174044490460766190250378762288471441192708135422183342100255526546774979837955776479605409228422311193717752764429574678673338555247740710412854865869,21245665339448997833298188755916923973719254812278240002472598455357582106310955103988713665215998457447373245456160729203130850483472975811162067,32453588691065453448841339924099029,2593465007256957743322532807118765133510651222201933594051830910605726644098908225100421346972548041011103847160661518637643214299090244448214,66314163054643593228988987846615,45780657949584041211086248643174379084187119082572075305588729481042029039853144289011709419469286246398380531702909198512089,281815078301197519606194828370069696475,2568159390231881893821167549423336367642594844588243928465070503348797179458651651961115480719632865347033677441689159570031107479047040511983,765283548991366391953533042833314612291772325870497555808728509196161802506422800128170944093310194161553582172092418198871561375985773758754803,33137962546470536756130868377047632947468879520880196986769821271419018282458689800104965769809731423688198601724337470943220,313496019315415270241841741872965887588740708831963288092037671814566617159084351194946755356712125012681210042706855741773770088270376953,52094399881040578316127084849978056495448235168980128548849884851300806829476522212497347307759107971436101732032577001320981075256453641485308859361845967825599597474066431]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 18154263086831666116598316876272370476171405974476724758717103831342212884382288761213393731980038342963441631978444245820772137398703816180574341920268367086069805743109997248344560961368236454220437706660434394492185726712697422417061027251578017762906782541618170241139585128446239719506323214987949769105826103313141804447995767577143248392101284198464357122903568940178070923865529849589303636510422033708509057484308029964993899619950806443381605639471042423826774610530925690468160472372732292974982435623335828544971621484898267867450423207215759690492196494444568932411168827810110859930261080411067984516205727851259772353168051343530254014503254804560554352489303386491475055686111405638472449740517970190654134293536856558498250413864717305608380631892773597254138933455647537405451710509757784857688772541025626961915698525405206561468785352667493018013342044699800298673123388981722462065422230911285100787366374339138467647551013149075618841431838777398692524445264250029107024133275476829664071626585268810686708987025715621334103953768373177126260321456168654902616351662817755855065005005137014328122705465763311619998008013093470515627054662710538137207899618233408236350785333589975353457976975220974322223227458703232992123924203036098235314033391335110582006888152435019034965967263196079864975811466126384648423119262507809138696191969982458700551405733444493791585069890547748560522524719748806518208639008436731842778238193222640971287814539231730723716965352458439403073287108700594292652800395533031557610491788534199187876607667847947125594618150049023199271075741124423631241819705626863104808646814771210405531690927260371811775623446502742198420051100771098021502134285961670842228744647500580361325341485324814122712327289004710144469193674528428647012065557726286635420545190337868586389690279875949066857377358716165556010021672358474705149971684227202549707158786826226226170613051327310201863435428305731135109951118226860571936668323537875296018093784363731480631360136920590536692664115625599218327672468462289997316886589498926235489078049097325407451902964537744371914706110990082988983838877886608656006182766741771540574105229170861320774310176114278783072892916995972156075834313908061250474384394729755806194754750063182562558197009905378635325582813552442901345910734099827243807180343618541934806720923285277300203381861842178287335307955797313859900608567724718635930124607049238707924792057423168381846403580033247300445505676315063564797612339172619821015139646286410269008799393283332250770679352474087791169457554222953473727173405436515836446968138374313312131935964812178904666344098759840744417335245405731463638203481410311082924480149828408313434245464196283241408246824287717677972121722207201056790839915263425240021739165044408336705474732951605291562727596486143241036500040899732800698547471755222378927540678006189503646860655411005146859117198832134112779224325786476474677866412131515300826245785897801702791207418294478664377623585834923318054828694723695569857074942771865746131383443124909880641174257787897374273221553999158829456205110689721089657442104329158374525491138184887438911308884406896364585004712841203491790508336985499557205776724525040364760299010987508894704)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [93418401976485155267765264017738600133272988997863471168239804553880536263551354743923196367794717449978429482291740518345541374183708143741,21038361724779576474183004564875971523728136966866894261985857563566751646349341101066516702981225029865951625234481981916226806536018727773778118,35121130452841282552986614301145946066954093569773040644623767657242235656167623837580533401128877278230972237799407545856345,765283548991366391953533042833314612291772325870497555810220478905385734568224050032867221172979518054650040355631837242418856805976849411846491,167142680146318,4671454717539379541522951370811437181201037570371295280363808882219573047776230396185641189869372545818156120140401925971920400857,38268557045338848717785470293946318606256438536083891065925986556521430544120749186229482979250218844718242228443398895100852504211967]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 87235904623743536571807914927661323273218104845986234486346939797931058494464616749807891896188962022046167556371824427241454131116569161411507471137868202156294758203073284860964628360598439895790097557037240872701614433939215200787374635926230162074461722792449226542882675984935139364702741375088908007979201102675672723161508791876029440136811394230338235637200461568264757264625205827773773019114089724342363613444193687312574849697972242272533858172228012246533931062340273569825670592049259545922815283772461699670826962772785792760161838346304661887821240693103852002563634883925091492871262884761802440365334385170779277099375114945282491833671632018518923152695966651044371355218577074249394949850130071682893816082347790298776501672901737401175246303184956167407870401148137291613067131802008250615670627157785471771528604178949690524683748335014819519277855441620170127926693303531419426061130362205133593176743126573234301972551860004926616746940936327084964291070590582939755077389323232962942047421237225762828202027390467433192867985886958953530917568020975556983413624778010139020432704795232423650037099907740733864843464819473909976133400540274807438219345027245176737188719157861501614409542715316549943620999358612746457132561008902080656183231563077730641602218946783121740074692019076046711813051404067012319273893165915468425036959332249287709686949474282777824727317095114000792661552054678199442919041528253568240501513861081645078680976911085922664217754091057096837536521194197177608020815744632181388742282149259746871913436981528896058467439795646384307127548865351501712569562514762353219060348955375820034191035124362823354181988013663777233552886242868411562904558091826082901305416820150392907309343043304298909792673934014961587314751346017023684787979433932555906812364288777333193256841999373315513480601435686406786361760528439876018878014574520368424476347182070582404981991902003427751506755309141734650938167757703857191683100493933954078016359292867982537249328742536552432858729131840860160088638763275280340027333561358802611887480071224450274586398021623878201957207080796954789289288968632044862959917963273002841836769868485012561519988252341215356132288261703554332141597714696754108041374247519750179142069439083588164822469528579827388878092095518770467354748152889173736373458654681284456691391526497187085988826839272907950643981553741480593335821542337230569577696409161572301124706875801982567933195618655576526860476705505979501061973135544023756752479259242495901594975200327971576713285264127269820639738136358162553734922755607926843480494931506362159624521271691357023175682910846085143007350316042915130397918832829845153653460406384702581835022579493566743634142793579523535604918579731760778896879077649824182603496399650841790423940779667835494579938016639120148523314589648317775870450874091047096921217737716575980096550310175725845035974523358404)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2532110859325733666113561904984576070094787295600870126800408289427996738583590617356596519002770702689098970041635943362]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 451 s17 12800 (Replay.Compact.unpack 451 12800 48203771202055257452012770037270376153256009070214906779284318645717076650635492655987891558726876795174428648111596040861995847017533735289114168302499467556795097245500640090313041521137266029320220973037833171453855227929689680564753729364646737190418969756654868865710821646064089125931576398021699019298534102392618380255722211049130986978671355058346129450334412664624285991696790357365262476094224326556371481142532023125379915479920336779018551779531055695217086049737058577128660801216004449842048686602794227539098604230371436611618769338729832385992719368235318385611746309719012965314415009305997971976934367363034530629961813888885631270660559773103634556372945519852321746158002843698653597739525915786890530430064225600189139266868753363776203563314745164803537590723947431783501580921897855027101482348899595354898225937793682574732863170861835928945697653000248410337222509702077091503256040602442549312282190817880423064484296862571807329508716499254596703181895010260759734863045958702351961173387423490158069899415203229452621006916228342743059723191349307325883127545300920547376006562869281550740698013872129371306997732502572645204630890524903318218596149290649879290143671666803124382895111238186649283699554745463034898951900133751047567992832747825542325897069989379052994273404673713672367818641290727431138187119413558492214135975255177331929737300542562323850932050054646830330567102966702418194642440131808942586343046063228189274037897149693694346485005826908270487089880049716777636002841960044538565580719918568505335775400266581722051339727642369010504760820092683530955402522514579492200155712503336154744356668997052557112832300937730915647832867675372652465516429181268674379498506125421920024771019277357841285883365877066551876446683418397013728182269950771778995654138650518651726583917915463109264713472492005794648280189360497165782813986548847141379628422200997004448993824340242134896335720030656532331488668294265746800974666993228590550397035457525029760659394184286536577101941864765234612450322907669286569186496172316283310704480260430714561619441980984941844193474405769917065953574189162162815343562732077732155777691778015630407723214282331133740762125552924426018572303092924683271169023195983744831816488211167988553726309854976338006452077948591477155313729040323856804721980430579680583629142352183786503318981601734541080602312134056956469529758330967359330234452765215611580062847622151079116467652901823328677105140176966778250173104023672675461511195392735443876193607267672071777858498247156952566112229897761737380506868970331729388922273599569973936228631096980)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3620269878370480917692427982931191774521146457692380469165586681702041780840 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 13250
  rw [show get s18 13250 = 3620269878370480917692427982931191774521146457692380469165586681702041780840 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3620269878370480917692427982931191774521146457692380469165586681702041780840)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b14 : f 14 = true)
    (b15 : f 15 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b30 : f 30 = false)
    (b33 : f 33 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = true)
    (b72 : f 72 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
    (b79 : f 79 = false)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b120 : f 120 = false)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3620269878370480917692427982931191774521146457692380469165586681702041780840 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3620269878370480917692427982931191774521146457692380469165586681702041780840 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=29 ∨ z.val=30 ∨ z.val=45 ∨ z.val=53 ∨ z.val=58 ∨ z.val=60 ∨ z.val=66 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=145 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=158 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=240 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b14,b15,b22,b26,b29,b30,b33,b49,b51,b61,b65,b67,b72,b76,b77,b78,b79,b86,b90,b102,b112,b113,b120,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have b14 : plus l z d 14 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 14 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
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
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b30 : plus l z d 30 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 30 = true ↔ (∃ i,(z i).2.val=29 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 29 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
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
    exact eq.mpr (j10.mpr trivial)
  have b72 : plus l z d 72 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 7 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j16.mpr trivial)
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
  have b78 : plus l z d 78 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
  have b79 : plus l z d 79 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 79 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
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
  have b112 : plus l z d 112 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b113 : plus l z d 113 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 48 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 48 1) (portPin (p:=z) (d:=d) (t:=l) hp 48 1 ins (by decide))
  have b120 : plus l z d 120 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j17.mp (eq.mp a))
  have b125 : plus l z d 125 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 1) (portPin (p:=z) (d:=d) (t:=l) hp 60 1 ins (by decide))
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b14 b15 b22 b26 b29 b30 b33 b49 b51 b61 b65 b67 b72 b76 b77 b78 b79 b86 b90 b102 b112 b113 b120 b125
