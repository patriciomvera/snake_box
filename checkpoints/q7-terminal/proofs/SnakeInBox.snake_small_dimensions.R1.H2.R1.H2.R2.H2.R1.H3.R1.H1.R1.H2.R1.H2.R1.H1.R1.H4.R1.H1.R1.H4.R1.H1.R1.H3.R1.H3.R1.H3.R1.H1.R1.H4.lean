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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4522433)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (leaf 4489617) (.fork (leaf 101716973625397) (leaf 39729766433))) (.fork (.fork (leaf 138003676356763) (leaf 466329117457)) (.fork (leaf 747768376060085868192602603558) (leaf 70926889590849))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16084282273381965851) (.fork (leaf 128108474212521) (leaf 56007327))) (.fork (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712)) (.fork (leaf 44562194537) (leaf 56628540203047)))) (.fork (.fork (.fork (leaf 4522485) (leaf 57842559)) (.fork (leaf 130303738880045) (leaf 141304224768221))) (.fork (.fork (leaf 70927023824959) (leaf 52615184480)) (.fork (leaf 131407143526599) (leaf 42548682827))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727329300533) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))) (.fork (.fork (leaf 97318524526761) (leaf 136903762043033)) (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 462973264647) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 54516201) (leaf 931005867666333557036501762136)) (.fork (leaf 127005875298439) (leaf 72018749857795))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [91, 67, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4391253) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 65427854876711)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)))) (.fork (.fork (.fork (leaf 4473269) (leaf 41206341687)) (.fork (leaf 114912724033677) (leaf 57236277))) (.fork (.fork (leaf 141304358904001) (leaf 59930162339885)) (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(monoC true 25 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56318661) (.fork (leaf 4391265) (leaf 689))) (.fork (.fork (leaf 113811198713999) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 4588029)))) (.fork (.fork (leaf 96211495673895) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (.fork (leaf 4407735) (leaf 43219853397)) (.fork (leaf 4489677) (leaf 66528440279127))))) :=
  ⟨⟨⟨(monoC true 20 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel)),⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 1074605100974805312646807699506) (leaf 68725987057693))) (.fork (.fork (leaf 38118957065) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (.fork (leaf 95119231787051) (leaf 1247920940039696207939779362936)) (.fork (leaf 58384713) (leaf 4440491))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 35 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105066770555) (.fork (leaf 4407763) (leaf 452503003883))) (.fork (.fork (leaf 99516876496949) (leaf 69825498701911)) (.fork (leaf 601) (leaf 109412615250051)))) (.fork (.fork (leaf 467537224469) (.fork (leaf 460020114175) (leaf 673))) (.fork (.fork (leaf 69823350956079) (leaf 1143928535577249675705230409806)) (.fork (leaf 140204444672183) (leaf 4506029))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 7 (by decide +kernel)),⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96211495673899) (.fork (leaf 4538837) (leaf 113812943986823))) (.fork (.fork (leaf 455724622579) (leaf 1084509830362490931464203583542)) (.fork (leaf 42817151055) (leaf 35737953542185)))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4506097)) (.fork (leaf 470893077275) (leaf 132503030833321))) (.fork (.fork (leaf 67626072629275) (leaf 136903762026649)) (.fork (leaf 107213323526147) (leaf 4292893))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207850852451) (.fork (leaf 4227393) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 4260137)) (.fork (leaf 132505178579145) (leaf 58384681)))) (.fork (.fork (leaf 4489723) (.fork (leaf 1158785629363652716748094996564) (leaf 119311307448517))) (.fork (.fork (leaf 51809779796) (leaf 56630687899719)) (.fork (leaf 4588005) (leaf 55450203))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 53, 113, 117] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(endC h 19 true (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42334217805837) (.fork (leaf 42145980485) (leaf 767577832769376733023948816406))) (.fork (.fork (leaf 110511187370119) (leaf 114912723574861)) (.fork (leaf 57285435) (leaf 4407727)))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4456857)) (.fork (leaf 56367819) (leaf 124801751244899))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 100616656707719)) (.fork (leaf 476933612333) (leaf 96214717030447))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023808577) (.fork (leaf 128108608430249) (leaf 106115288719541))) (.fork (.fork (leaf 43756789853) (leaf 4407775)) (.fork (leaf 94018647187587) (leaf 53926305)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 4440523) (leaf 4538779))) (.fork (.fork (leaf 48453926946) (leaf 55530505183301)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 4342099) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 58384741) (leaf 4571561)) (.fork (leaf 841863304062557166928214507540) (leaf 139105067229307)))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 1153833264669805403740172337234)) (.fork (leaf 4571585) (leaf 49796268086))) (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 4227337))))) :=
  ⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702591025205) (.fork (leaf 40132468775) (leaf 138003407790235))) (.fork (.fork (leaf 109411004637315) (leaf 4407791)) (.fork (leaf 57056031) (leaf 1163737993836125587323841855574)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 44964896879) (leaf 4440533)) (.fork (leaf 66527500754985) (leaf 55614063))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42682916941) (.fork (leaf 31339772813353) (leaf 53565813))) (.fork (.fork (leaf 4424177) (leaf 57465681)) (.fork (leaf 132503030849709) (leaf 67626206978075)))) (.fork (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 703197093815532109814848192524)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 130307497500845)) (.fork (leaf 56548065) (leaf 792339658304644129070137147440))))) :=
  ⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54663675) (.fork (leaf 732911281978543932467369525284) (leaf 4276601))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 51407077454) (leaf 47834058006599)))) (.fork (.fork (.fork (leaf 4473317) (leaf 453979579121)) (.fork (leaf 623) (leaf 92918464454791))) (.fork (.fork (leaf 53330676293661) (leaf 121510062301325)) (.fork (leaf 1064685864255900868649226977326) (leaf 1010214688548219814063071363096))))) :=
  ⟨⟨⟨(monoC true 11 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 461496689413) (.fork (leaf 106115691372719) (leaf 42686259806))) (.fork (.fork (leaf 70927023349823) (leaf 113811198697607)) (.fork (leaf 444985893593) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 58203051) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 647))) (.fork (.fork (leaf 55528894341157) (leaf 827006209980988204657079271438)) (.fork (leaf 136905641205941) (leaf 106113677861009))))) :=
  ⟨⟨⟨(incC true 20 41 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 30 10 (by decide)),(incC true 17 35 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57662313) (.fork (leaf 4530727) (leaf 140203907735727))) (.fork (.fork (leaf 4440475) (leaf 464852542219)) (.fork (leaf 99515801968661) (leaf 64328477483107)))) (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 95115071037453))))) :=
  ⟨⟨⟨(monoC true 27 10 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926889607261) (.fork (leaf 117111747322053) (leaf 50601672770))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4972718)) (.fork (leaf 57105189) (leaf 35737416622125)))) (.fork (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (.fork (leaf 69823216672815) (leaf 113809185431687)) (.fork (leaf 58022805) (leaf 4235779))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489725) (.fork (leaf 127007083520135) (leaf 66527500738601))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 128106594902153) (leaf 69827109511271)))) (.fork (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 132503030833297))) (.fork (.fork (leaf 53332555767837) (leaf 4522497)) (.fork (leaf 4432411) (leaf 4374813))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456905) (.fork (leaf 464449839883) (leaf 4325697))) (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 137997098901619) (leaf 58384693)))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 1158785629363652716749034520660)) (.fork (leaf 70927023825015) (leaf 52212482138))) (.fork (.fork (leaf 631) (leaf 110511187435657)) (.fork (leaf 437334549187) (leaf 121509793800269))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),⟨(incC true 22 44 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(endC h 25 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 141303956250817))) (.fork (.fork (leaf 76425118900227) (leaf 16516663028424859803)) (.fork (leaf 4260169) (leaf 138004481728715)))) (.fork (.fork (leaf 4538777) (.fork (leaf 124801482776611) (leaf 132505178595533))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 100617059360903)) (.fork (leaf 58399683) (leaf 11545476112387))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332287348809) (.fork (leaf 140204578824383) (leaf 70927023611969))) (.fork (.fork (leaf 85214097530891) (leaf 132506789388457)) (.fork (leaf 119307280507029) (leaf 136901614297269)))) (.fork (.fork (.fork (leaf 655) (leaf 112711552868493)) (.fork (leaf 56628540153895) (leaf 4211023))) (.fork (.fork (leaf 473577759523) (leaf 99517816021045)) (.fork (leaf 583) (leaf 101716972740661))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538827) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557))) (.fork (.fork (leaf 48856629288) (leaf 55073325)) (.fork (leaf 935920755438411884356153589818) (leaf 4497955)))) (.fork (.fork (leaf 4424105) (.fork (leaf 58384761) (leaf 4555177))) (.fork (.fork (leaf 140204713140347) (leaf 4555201)) (.fork (leaf 55530505150469) (leaf 4473315))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩,⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506001) (.fork (leaf 57729259741193) (leaf 101716973494325))) (.fork (.fork (leaf 593) (leaf 138003407855771)) (.fork (leaf 91818818592899) (leaf 105015105871919)))) (.fork (.fork (.fork (leaf 4432411) (leaf 16079778123998781467)) (.fork (leaf 136905372803273) (leaf 101716973658265))) (.fork (.fork (leaf 665) (leaf 35738356211759)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66527500755017) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (.fork (leaf 635) (leaf 35737953558581)) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 57449295) (.fork (leaf 106114751783085) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 132507057627309) (leaf 56531679)) (.fork (leaf 1104319288879598739917588643902) (leaf 792339658304644129070137081888))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 26 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72019286728707) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 56631493189671) (leaf 55401045)) (.fork (leaf 4522421) (leaf 615)))) (.fork (.fork (.fork (leaf 114912724033613) (leaf 1064700371365736244199323451438)) (.fork (leaf 35737416605737) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54303183) (.fork (leaf 4407759) (leaf 53331750395977))) (.fork (.fork (leaf 135805189939383) (leaf 99517413531813)) (.fork (leaf 58186665) (leaf 54494462076)))) (.fork (.fork (leaf 457066963705) (.fork (leaf 645) (leaf 29140078370853))) (.fork (.fork (leaf 66528440279095) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 40134925950981))))) :=
  ⟨⟨⟨(monoC true 9 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 17 35 6 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 99509627953173))) (.fork (.fork (leaf 4587977) (leaf 132507192058031)) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 129208120270947)) (.fork (leaf 54876693) (leaf 4210987))) (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 58384717) (leaf 4489643))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 4440531) (leaf 124808194449539))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 4342025) (leaf 134702322458677)))) (.fork (.fork (leaf 40669405231) (.fork (leaf 965653078595662189055595044870) (leaf 57088803))) (.fork (.fork (leaf 66526426865737) (leaf 70926620958785)) (.fork (leaf 67627146567723) (leaf 56171187))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 4260193) (leaf 45501833335))) (.fork (.fork (leaf 443509318355) (leaf 53331750412361)) (.fork (leaf 58006419) (leaf 4555181)))) (.fork (.fork (.fork (leaf 4440573) (leaf 4587989)) (.fork (leaf 69827243532351) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 1138976170883411369896697167948)) (.fork (leaf 4530727) (leaf 106114751766673))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53332555767885) (.fork (leaf 4456961) (leaf 4325661))) (.fork (.fork (leaf 16480616639220310139) (leaf 45631544647683)) (.fork (leaf 4407743) (leaf 46843117578)))) (.fork (.fork (.fork (leaf 4260161) (leaf 448073278175)) (.fork (leaf 4276521) (leaf 114912724066449))) (.fork (.fork (leaf 4391289) (leaf 58384685)) (.fork (leaf 130304007577645) (leaf 4522491))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1158785629363639204299945443412) (.fork (leaf 51944013910) (leaf 131407277777123))) (.fork (.fork (leaf 454248047345) (leaf 629)) (.fork (leaf 4210999) (leaf 110512261111943)))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892)) (.fork (leaf 4456879) (leaf 138004616012003))) (.fork (.fork (leaf 4473241) (leaf 461765157637)) (.fork (leaf 140200686117039) (leaf 124802288115811))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 4407799) (leaf 58383297))) (.fork (.fork (leaf 140204578889919) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313)))) (.fork (.fork (leaf 53332287299617) (.fork (leaf 653) (leaf 111610833232003))) (.fork (.fork (leaf 56628003282983) (leaf 134705544077493)) (.fork (leaf 653673446877058986333161201670) (leaf 103915996995637))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99513654485013) (.fork (leaf 4596271) (leaf 131407143362735))) (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701)))) (.fork (.fork (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)) (.fork (leaf 55056939) (leaf 95111044505643))) (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (leaf 58384743))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(endC h 50 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771))) (.fork (.fork (leaf 95115071070253) (leaf 4596271)) (.fork (leaf 4571537) (leaf 103915996749877)))) (.fork (.fork (leaf 599) (.fork (leaf 91819355463811) (leaf 112707257376845))) (.fork (.fork (leaf 4456943) (leaf 53332287332425)) (.fork (leaf 4210991) (leaf 70926889394241))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67627280851043) (.fork (leaf 132506789159081) (leaf 119309428007063))) (.fork (.fork (leaf 56138415) (leaf 136901614280857)) (.fork (leaf 871577492225609516479488393296) (leaf 671)))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 53331750412365)) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 4473301) (leaf 69827243728959)) (.fork (leaf 57731273269289) (leaf 455590388467))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 5218380) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 4456945) (leaf 470758843163)) (.fork (leaf 106114751766697) (leaf 67626341195803)))) (.fork (.fork (leaf 4227357) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503))) (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 463241732871) (leaf 125909315919971))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 54680061) (leaf 132505178595473))) (.fork (.fork (leaf 4301323) (leaf 58384669)) (.fork (leaf 4309293) (leaf 4268551)))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 4506085)) (.fork (leaf 55433817) (leaf 24740957888517))) (.fork (.fork (leaf 41877512257) (leaf 1178595087991454503742496538716)) (.fork (leaf 110510650499207) (leaf 121510062301261))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(endC h 13 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 56351433) (leaf 5218911)) (.fork (leaf 96218610196615) (leaf 476799378221)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 55827081) (leaf 4555191))) (.fork (.fork (leaf 43488321625) (leaf 85221614641283)) (.fork (leaf 136905641074869) (leaf 68725718491165))))) :=
  ⟨⟨⟨(monoC true 25 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel)),⟨(monoC true 17 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 38655893521) (.fork (leaf 1168690358751333830316596461656) (leaf 132507191861423))) (.fork (.fork (leaf 4489627) (leaf 1109271653573446052925511303232)) (.fork (leaf 48185458718) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 125907840344261) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 4424117))))) :=
  ⟨⟨⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139103053717709) (.fork (leaf 4473223) (leaf 53002939))) (.fork (.fork (leaf 121510062301381) (leaf 467805692693)) (.fork (leaf 66526963769417) (leaf 15935667331822084195)))) (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 138001260044443))) (.fork (.fork (leaf 681) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 4235779))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(incC true 19 38 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 66524279119913))) (.fork (.fork (leaf 53746059) (leaf 54428711542787)) (.fork (leaf 138005152948451) (leaf 68725987057741)))) (.fork (.fork (.fork (leaf 99513654485043) (leaf 136903761928345)) (.fork (leaf 4473289) (leaf 56711925))) (.fork (.fork (leaf 4358465) (leaf 133606032564323)) (.fork (leaf 132505178579089) (leaf 137997098901611))))) :=
  ⟨⟨⟨(monoC true 17 5 (by decide)),⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384695) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 128108608643239) (leaf 100615582834823)) (.fork (leaf 105015642742935) (leaf 42414448713)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 130305886822477) (leaf 66528306044981))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 80823165411331)) (.fork (leaf 16512158879041675419) (leaf 138004481728683))))) :=
  ⟨⟨⟨(endC h 26 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571545) (.fork (leaf 56498907) (leaf 140200551833775))) (.fork (.fork (leaf 124802288148579) (leaf 54483429)) (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (leaf 478410187567) (leaf 37933755179011)) (.fork (leaf 131403384971311) (leaf 66526963769431))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57826173) (.fork (leaf 134702322573365) (leaf 134702322065461))) (.fork (.fork (leaf 4587993) (leaf 91818415939715)) (.fork (leaf 466194883345) (leaf 4456897)))) (.fork (.fork (leaf 4243813) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))) (.fork (.fork (leaf 451160662759) (leaf 139105066262651)) (.fork (leaf 4522489) (leaf 4456873))))) :=
  ⟨⟨⟨(monoC true 28 9 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384765) (.fork (leaf 70925010083873) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)) (.fork (leaf 97318524526737) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 463107498759)) (.fork (leaf 1104319288916514748262167855166) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4260217) (leaf 72020360470531)) (.fork (leaf 138004481400955) (leaf 4243757))))) :=
  ⟨⟨⟨(endC h 61 true (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4440549) (leaf 55417431))) (.fork (.fork (leaf 4555189) (leaf 41743278143)) (.fork (leaf 84122371432583) (leaf 53188935)))) (.fork (.fork (.fork (leaf 4334095) (leaf 57252663)) (.fork (leaf 141304224751857) (leaf 4587991))) (.fork (.fork (leaf 120406925860891) (leaf 16512123694669062235)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 141304358985967)))) (.fork (.fork (.fork (leaf 54628696190) (leaf 132506789404873)) (.fork (leaf 55810695) (leaf 4473271))) (.fork (.fork (leaf 43354087511) (leaf 1183547452611514839356069363806)) (.fork (leaf 29140078338053) (leaf 4538829))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 4440499) (leaf 51132995575837))) (.fork (.fork (leaf 99513654517813) (leaf 1134023806189564056888371396682)) (.fork (leaf 4407707) (leaf 59930430972003)))) (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 137997233119339))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 4506027)) (.fork (leaf 4243797) (leaf 140204578791547))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 50467438656) (leaf 116008879808643))) (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 69825498701903) (leaf 4972590)))) (.fork (.fork (.fork (leaf 4407687) (leaf 467671458581)) (.fork (leaf 131404458745903) (leaf 141304358969585))) (.fork (.fork (leaf 26941189365801) (leaf 136905775325399)) (.fork (leaf 119311039013063) (leaf 460154348287))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 4292961) (leaf 679))) (.fork (.fork (leaf 96216999387271) (leaf 136905775440055)) (.fork (leaf 4571565) (leaf 4465183)))) (.fork (.fork (leaf 96210421899279) (.fork (leaf 118210990497927) (leaf 66527500738633))) (.fork (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382)) (.fork (leaf 42951385169) (leaf 66524816023605))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138976170883411369896697168012) (.fork (leaf 4555249) (leaf 132504104607917))) (.fork (.fork (leaf 4342045) (leaf 16476112489837125755)) (.fork (leaf 56695539) (leaf 4292929)))) (.fork (.fork (.fork (leaf 127008962797667) (leaf 4309289)) (.fork (leaf 137997233135739) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 4391293) (leaf 135805324288227)) (.fork (leaf 42280214599) (leaf 4440541))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 67627683438643) (leaf 138004750229731))) (.fork (.fork (leaf 4522393) (leaf 931005867666333557035696324664)) (.fork (leaf 4456951) (leaf 127004935774343)))) (.fork (.fork (leaf 478275953455) (.fork (leaf 7147429601283) (leaf 119311441666247))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 101717107974297) (leaf 43891023967))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 31 62 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 441898509007) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787))) (.fork (.fork (leaf 39058595863) (leaf 762606125262424593148619816980)) (.fork (leaf 78624276406403) (leaf 466060649233)))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 4407723))))) :=
  ⟨⟨⟨(incC true 7 14 3 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩,⟨⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557166928214507588) (.fork (leaf 139105067032699) (leaf 119311441764563))) (.fork (.fork (leaf 4358523) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 40266702889) (leaf 109411541508227))) (.fork (.fork (leaf 57072417) (leaf 66526963769429)) (.fork (leaf 136904835670185) (leaf 56154801))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 45099130993) (.fork (leaf 443375084243) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 57990033) (leaf 4489645)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)))) (.fork (.fork (.fork (leaf 53286355050) (leaf 118209782145159)) (.fork (leaf 55630449) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 66524279136309) (leaf 4489713)) (.fork (leaf 97318390276241) (leaf 67626072694811))))) :=
  ⟨⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),⟨(incC true 8 16 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 4243741) (leaf 4211019))) (.fork (.fork (leaf 127008827564131) (leaf 447939044063)) (.fork (leaf 4227369) (leaf 4325753)))) (.fork (.fork (leaf 4440571) (.fork (leaf 114912724066501) (leaf 4555237))) (.fork (.fork (leaf 454113813233) (leaf 42334217674757)) (.fork (leaf 625) (leaf 767577834835439091427274276902))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 130306155323469) (leaf 67627817787491))) (.fork (.fork (leaf 128107668906181) (leaf 4424089)) (.fork (leaf 461630923525) (leaf 445120127705)))) (.fork (.fork (.fork (leaf 58219437) (leaf 70927023808609)) (.fork (leaf 457335431929) (leaf 4571575))) (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 30239724216359) (leaf 139104664461493))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 7 (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 577) (.fork (leaf 4563499) (leaf 4407755))) (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 46734412161093) (leaf 133606435217507)))) (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)) (.fork (leaf 138005018534011) (leaf 97318389293101))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 65427854876743) (leaf 4440501))) (.fork (.fork (leaf 112707257475149) (leaf 128107668906183)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 4366867) (leaf 46173003905)) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 4268551) (leaf 643)) (.fork (leaf 4440525) (leaf 69827109511223))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 53332555702301))) (.fork (.fork (leaf 4588033) (leaf 4506057)) (.fork (leaf 140203907735783) (leaf 464584073995)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 4571583) (leaf 47380054034))) (.fork (.fork (leaf 4374849) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 836910939368709853920291733522) (leaf 58384705))) (.fork (.fork (leaf 34637770743847) (leaf 1158785629363652716749034913876)) (.fork (leaf 70927023824991) (leaf 118207768879239)))) (.fork (.fork (.fork (leaf 633) (leaf 110512261243017)) (.fork (leaf 112713163448397) (leaf 66528305913909))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)) (.fork (leaf 99517815234611) (leaf 119311441666201))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 89619258433539) (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 4309321) (leaf 132507057823917)) (.fork (leaf 56515293) (leaf 54499815)))) (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527)) (.fork (leaf 7129) (leaf 70926889590881))) (.fork (.fork (leaf 85218258296859) (leaf 136904835899561)) (.fork (leaf 106115288703129) (leaf 871577492225609516479219892256))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(monoC true 10 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 473711993635) (.fork (leaf 103916265447477) (leaf 138003542139035))) (.fork (.fork (leaf 109410601984131) (leaf 112705378295877)) (.fork (leaf 56924943) (leaf 4489665)))) (.fork (.fork (.fork (leaf 49259331630) (leaf 4407779)) (.fork (leaf 4456849) (leaf 95115071037483))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257))))) :=
  ⟨⟨⟨(incC true 28 56 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4522433)) (.fork (leaf 46734412128261) (leaf 4440547)))) (.fork (.fork (leaf 4489617) (.fork (leaf 101716973625397) (leaf 39729766433))) (.fork (.fork (leaf 138003676356763) (leaf 466329117457)) (.fork (leaf 747768376060085868192602603558) (leaf 70926889590849))))) (.fork (.fork (.fork (leaf 16084282273381965851) (.fork (leaf 128108474212521) (leaf 56007327))) (.fork (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712)) (.fork (leaf 44562194537) (leaf 56628540203047)))) (.fork (.fork (.fork (leaf 4522485) (leaf 57842559)) (.fork (leaf 130303738880045) (leaf 141304224768221))) (.fork (.fork (leaf 70927023824959) (leaf 52615184480)) (.fork (leaf 131407143526599) (leaf 42548682827)))))) (.fork (.fork (.fork (.fork (leaf 68727329300533) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))) (.fork (.fork (leaf 97318524526761) (leaf 136903762043033)) (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 462973264647) (leaf 792339658304644127970357018656))) (.fork (.fork (leaf 54516201) (leaf 931005867666333557036501762136)) (.fork (leaf 127005875298439) (leaf 72018749857795))))) (.fork (.fork (.fork (leaf 4391253) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 65427854876711)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)))) (.fork (.fork (.fork (leaf 4473269) (leaf 41206341687)) (.fork (leaf 114912724033677) (leaf 57236277))) (.fork (.fork (leaf 141304358904001) (leaf 59930162339885)) (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56318661) (.fork (leaf 4391265) (leaf 689))) (.fork (.fork (leaf 113811198713999) (leaf 124806583574659)) (.fork (leaf 475457037097) (leaf 4588029)))) (.fork (.fork (leaf 96211495673895) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (.fork (leaf 4407735) (leaf 43219853397)) (.fork (leaf 4489677) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 1074605100974805312646807699506) (leaf 68725987057693))) (.fork (.fork (leaf 38118957065) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311)))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307))) (.fork (.fork (leaf 95119231787051) (leaf 1247920940039696207939779362936)) (.fork (leaf 58384713) (leaf 4440491)))))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (.fork (leaf 4407763) (leaf 452503003883))) (.fork (.fork (leaf 99516876496949) (leaf 69825498701911)) (.fork (leaf 601) (leaf 109412615250051)))) (.fork (.fork (leaf 467537224469) (.fork (leaf 460020114175) (leaf 673))) (.fork (.fork (leaf 69823350956079) (leaf 1143928535577249675705230409806)) (.fork (leaf 140204444672183) (leaf 4506029))))) (.fork (.fork (.fork (leaf 96211495673899) (.fork (leaf 4538837) (leaf 113812943986823))) (.fork (.fork (leaf 455724622579) (leaf 1084509830362490931464203583542)) (.fork (leaf 42817151055) (leaf 35737953542185)))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 4506097)) (.fork (leaf 470893077275) (leaf 132503030833321))) (.fork (.fork (leaf 67626072629275) (leaf 136903762026649)) (.fork (leaf 107213323526147) (leaf 4292893)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129207850852451) (.fork (leaf 4227393) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 4260137)) (.fork (leaf 132505178579145) (leaf 58384681)))) (.fork (.fork (leaf 4489723) (.fork (leaf 1158785629363652716748094996564) (leaf 119311307448517))) (.fork (.fork (leaf 51809779796) (leaf 56630687899719)) (.fork (leaf 4588005) (leaf 55450203))))) (.fork (.fork (.fork (leaf 42334217805837) (.fork (leaf 42145980485) (leaf 767577832769376733023948816406))) (.fork (.fork (leaf 110511187370119) (leaf 114912723574861)) (.fork (leaf 57285435) (leaf 4407727)))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 4456857)) (.fork (leaf 56367819) (leaf 124801751244899))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 100616656707719)) (.fork (leaf 476933612333) (leaf 96214717030447)))))) (.fork (.fork (.fork (.fork (leaf 70927023808577) (.fork (leaf 128108608430249) (leaf 106115288719541))) (.fork (.fork (leaf 43756789853) (leaf 4407775)) (.fork (leaf 94018647187587) (leaf 53926305)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 4440523) (leaf 4538779))) (.fork (.fork (leaf 48453926946) (leaf 55530505183301)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))))) (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 4342099) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 58384741) (leaf 4571561)) (.fork (leaf 841863304062557166928214507540) (leaf 139105067229307)))) (.fork (.fork (.fork (leaf 95111044505613) (leaf 1153833264669805403740172337234)) (.fork (leaf 4571585) (leaf 49796268086))) (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 4227337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702591025205) (.fork (leaf 40132468775) (leaf 138003407790235))) (.fork (.fork (leaf 109411004637315) (leaf 4407791)) (.fork (leaf 57056031) (leaf 1163737993836125587323841855574)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 44964896879) (leaf 4440533)) (.fork (leaf 66527500754985) (leaf 55614063))))) (.fork (.fork (.fork (leaf 42682916941) (.fork (leaf 31339772813353) (leaf 53565813))) (.fork (.fork (leaf 4424177) (leaf 57465681)) (.fork (leaf 132503030849709) (leaf 67626206978075)))) (.fork (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 703197093815532109814848192524)) (.fork (leaf 1129066605497276867736515969096) (leaf 16480603444543774819))) (.fork (.fork (leaf 817101480593356629586108497930) (leaf 130307497500845)) (.fork (leaf 56548065) (leaf 792339658304644129070137147440)))))) (.fork (.fork (.fork (.fork (leaf 54663675) (.fork (leaf 732911281978543932467369525284) (leaf 4276601))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 51407077454) (leaf 47834058006599)))) (.fork (.fork (.fork (leaf 4473317) (leaf 453979579121)) (.fork (leaf 623) (leaf 92918464454791))) (.fork (.fork (leaf 53330676293661) (leaf 121510062301325)) (.fork (leaf 1064685864255900868649226977326) (leaf 1010214688548219814063071363096))))) (.fork (.fork (.fork (leaf 461496689413) (.fork (leaf 106115691372719) (leaf 42686259806))) (.fork (.fork (leaf 70927023349823) (leaf 113811198697607)) (.fork (leaf 444985893593) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 58203051) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 647))) (.fork (.fork (leaf 55528894341157) (leaf 827006209980988204657079271438)) (.fork (leaf 136905641205941) (leaf 106113677861009))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57662313) (.fork (leaf 4530727) (leaf 140203907735727))) (.fork (.fork (leaf 4440475) (leaf 464852542219)) (.fork (leaf 99515801968661) (leaf 64328477483107)))) (.fork (.fork (leaf 990414902064898750246514917392) (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)) (.fork (leaf 140204578660475) (leaf 95115071037453))))) (.fork (.fork (.fork (leaf 70926889607261) (.fork (leaf 117111747322053) (leaf 50601672770))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4972718)) (.fork (leaf 57105189) (leaf 35737416622125)))) (.fork (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (.fork (leaf 69823216672815) (leaf 113809185431687)) (.fork (leaf 58022805) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (.fork (leaf 127007083520135) (leaf 66527500738601))) (.fork (.fork (leaf 53823291506) (leaf 641)) (.fork (leaf 128106594902153) (leaf 69827109511271)))) (.fork (.fork (leaf 4588017) (.fork (leaf 57613155) (leaf 132503030833297))) (.fork (.fork (leaf 53332555767837) (leaf 4522497)) (.fork (leaf 4432411) (leaf 4374813))))) (.fork (.fork (.fork (leaf 4456905) (.fork (leaf 464449839883) (leaf 4325697))) (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 137997098901619) (leaf 58384693)))) (.fork (.fork (.fork (leaf 130303739076653) (leaf 1158785629363652716749034520660)) (.fork (leaf 70927023825015) (leaf 52212482138))) (.fork (.fork (leaf 631) (leaf 110511187435657)) (.fork (leaf 437334549187) (leaf 121509793800269))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (.fork (leaf 1228113899115946189564484649072) (leaf 141303956250817))) (.fork (.fork (leaf 76425118900227) (leaf 16516663028424859803)) (.fork (leaf 4260169) (leaf 138004481728715)))) (.fork (.fork (leaf 4538777) (.fork (leaf 124801482776611) (leaf 132505178595533))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 100617059360903)) (.fork (leaf 58399683) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 53332287348809) (.fork (leaf 140204578824383) (leaf 70927023611969))) (.fork (.fork (leaf 85214097530891) (leaf 132506789388457)) (.fork (leaf 119307280507029) (leaf 136901614297269)))) (.fork (.fork (.fork (leaf 655) (leaf 112711552868493)) (.fork (leaf 56628540153895) (leaf 4211023))) (.fork (.fork (leaf 473577759523) (leaf 99517816021045)) (.fork (leaf 583) (leaf 101716972740661)))))) (.fork (.fork (.fork (.fork (leaf 4538827) (.fork (leaf 1223161534422098876556561989742) (leaf 56908557))) (.fork (.fork (leaf 48856629288) (leaf 55073325)) (.fork (leaf 935920755438411884356153589818) (leaf 4497955)))) (.fork (.fork (leaf 4424105) (.fork (leaf 58384761) (leaf 4555177))) (.fork (.fork (leaf 140204713140347) (leaf 4555201)) (.fork (leaf 55530505150469) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506001) (.fork (leaf 57729259741193) (leaf 101716973494325))) (.fork (.fork (leaf 593) (leaf 138003407855771)) (.fork (leaf 91818818592899) (leaf 105015105871919)))) (.fork (.fork (.fork (leaf 4432411) (leaf 16079778123998781467)) (.fork (leaf 136905372803273) (leaf 101716973658265))) (.fork (.fork (leaf 665) (leaf 35738356211759)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500755017) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (.fork (leaf 635) (leaf 35737953558581)) (.fork (leaf 68727329169461) (leaf 1228113899115955198964373258352)))) (.fork (.fork (leaf 57449295) (.fork (leaf 106114751783085) (leaf 1129071441495703231432567619656))) (.fork (.fork (leaf 132507057627309) (leaf 56531679)) (.fork (leaf 1104319288879598739917588643902) (leaf 792339658304644129070137081888))))) (.fork (.fork (.fork (leaf 72019286728707) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 56631493189671) (leaf 55401045)) (.fork (leaf 4522421) (leaf 615)))) (.fork (.fork (.fork (leaf 114912724033613) (leaf 1064700371365736244199323451438)) (.fork (leaf 35737416605737) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110)))))) (.fork (.fork (.fork (.fork (leaf 54303183) (.fork (leaf 4407759) (leaf 53331750395977))) (.fork (.fork (leaf 135805189939383) (leaf 99517413531813)) (.fork (leaf 58186665) (leaf 54494462076)))) (.fork (.fork (leaf 457066963705) (.fork (leaf 645) (leaf 29140078370853))) (.fork (.fork (leaf 66528440279095) (leaf 138005018599603)) (.fork (leaf 57645927) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 569) (leaf 99509627953173))) (.fork (.fork (leaf 4587977) (leaf 132507192058031)) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 129208120270947)) (.fork (leaf 54876693) (leaf 4210987))) (.fork (.fork (leaf 132505178546321) (leaf 137997233119347)) (.fork (leaf 58384717) (leaf 4489643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 4440531) (leaf 124808194449539))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 4342025) (leaf 134702322458677)))) (.fork (.fork (leaf 40669405231) (.fork (leaf 965653078595662189055595044870) (leaf 57088803))) (.fork (.fork (leaf 66526426865737) (leaf 70926620958785)) (.fork (leaf 67627146567723) (leaf 56171187))))) (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 4260193) (leaf 45501833335))) (.fork (.fork (leaf 443509318355) (leaf 53331750412361)) (.fork (leaf 58006419) (leaf 4555181)))) (.fork (.fork (.fork (leaf 4440573) (leaf 4587989)) (.fork (leaf 69827243532351) (leaf 1084509830362490931464203714614))) (.fork (.fork (leaf 639) (leaf 1138976170883411369896697167948)) (.fork (leaf 4530727) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 53332555767885) (.fork (leaf 4456961) (leaf 4325661))) (.fork (.fork (leaf 16480616639220310139) (leaf 45631544647683)) (.fork (leaf 4407743) (leaf 46843117578)))) (.fork (.fork (.fork (leaf 4260161) (leaf 448073278175)) (.fork (leaf 4276521) (leaf 114912724066449))) (.fork (.fork (leaf 4391289) (leaf 58384685)) (.fork (leaf 130304007577645) (leaf 4522491))))) (.fork (.fork (.fork (leaf 1158785629363639204299945443412) (.fork (leaf 51944013910) (leaf 131407277777123))) (.fork (.fork (leaf 454248047345) (leaf 629)) (.fork (leaf 4210999) (leaf 110512261111943)))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892)) (.fork (leaf 4456879) (leaf 138004616012003))) (.fork (.fork (leaf 4473241) (leaf 461765157637)) (.fork (leaf 140200686117039) (leaf 124802288115811)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 931005867666333555936184696888) (.fork (leaf 4407799) (leaf 58383297))) (.fork (.fork (leaf 140204578889919) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313)))) (.fork (.fork (leaf 53332287299617) (.fork (leaf 653) (leaf 111610833232003))) (.fork (.fork (leaf 56628003282983) (leaf 134705544077493)) (.fork (leaf 653673446877058986333161201670) (leaf 103915996995637))))) (.fork (.fork (.fork (leaf 99513654485013) (.fork (leaf 4596271) (leaf 131407143362735))) (.fork (.fork (leaf 4571547) (leaf 56892171)) (.fork (leaf 1109271653573455062324326301760) (leaf 42336097181701)))) (.fork (.fork (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)) (.fork (leaf 55056939) (leaf 95111044505643))) (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (leaf 58384743)))))) (.fork (.fork (.fork (.fork (leaf 1054795642494563965795006758954) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771))) (.fork (.fork (leaf 95115071070253) (leaf 4596271)) (.fork (leaf 4571537) (leaf 103915996749877)))) (.fork (.fork (leaf 599) (.fork (leaf 91819355463811) (leaf 112707257376845))) (.fork (.fork (leaf 4456943) (leaf 53332287332425)) (.fork (leaf 4210991) (leaf 70926889394241))))) (.fork (.fork (.fork (leaf 67627280851043) (.fork (leaf 132506789159081) (leaf 119309428007063))) (.fork (.fork (leaf 56138415) (leaf 136901614280857)) (.fork (leaf 871577492225609516479488393296) (leaf 671)))) (.fork (.fork (.fork (leaf 69823350956087) (leaf 53331750412365)) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 4473301) (leaf 69827243728959)) (.fork (leaf 57731273269289) (leaf 455590388467))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1084509830362490931463398277174) (.fork (leaf 5218380) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 4456945) (leaf 470758843163)) (.fork (leaf 106114751766697) (leaf 67626341195803)))) (.fork (.fork (leaf 4227357) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503))) (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 463241732871) (leaf 125909315919971))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 54680061) (leaf 132505178595473))) (.fork (.fork (leaf 4301323) (leaf 58384669)) (.fork (leaf 4309293) (leaf 4268551)))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 4506085)) (.fork (leaf 55433817) (leaf 24740957888517))) (.fork (.fork (leaf 41877512257) (leaf 1178595087991454503742496538716)) (.fork (leaf 110510650499207) (leaf 121510062301261)))))) (.fork (.fork (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 56351433) (leaf 5218911)) (.fork (leaf 96218610196615) (leaf 476799378221)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 55827081) (leaf 4555191))) (.fork (.fork (leaf 43488321625) (leaf 85221614641283)) (.fork (leaf 136905641074869) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 38655893521) (.fork (leaf 1168690358751333830316596461656) (leaf 132507191861423))) (.fork (.fork (leaf 4489627) (leaf 1109271653573446052925511303232)) (.fork (leaf 48185458718) (leaf 990414902064898750246649135120)))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 125907840344261) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 4424117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103053717709) (.fork (leaf 4473223) (leaf 53002939))) (.fork (.fork (leaf 121510062301381) (leaf 467805692693)) (.fork (leaf 66526963769417) (leaf 15935667331822084195)))) (.fork (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 460288582399) (leaf 138001260044443))) (.fork (.fork (leaf 681) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 4235779))))) (.fork (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 66524279119913))) (.fork (.fork (leaf 53746059) (leaf 54428711542787)) (.fork (leaf 138005152948451) (leaf 68725987057741)))) (.fork (.fork (.fork (leaf 99513654485043) (leaf 136903761928345)) (.fork (leaf 4473289) (leaf 56711925))) (.fork (.fork (leaf 4358465) (leaf 133606032564323)) (.fork (leaf 132505178579089) (leaf 137997098901611)))))) (.fork (.fork (.fork (.fork (leaf 58384695) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 128108608643239) (leaf 100615582834823)) (.fork (leaf 105015642742935) (leaf 42414448713)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 130305886822477) (leaf 66528306044981))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 80823165411331)) (.fork (leaf 16512158879041675419) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 4571545) (.fork (leaf 56498907) (leaf 140200551833775))) (.fork (.fork (leaf 124802288148579) (leaf 54483429)) (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032)))) (.fork (.fork (.fork (leaf 478410187567) (leaf 37933755179011)) (.fork (leaf 131403384971311) (leaf 66526963769431))) (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480))))))) (.fork (.fork (.fork (.fork (.fork (leaf 57826173) (.fork (leaf 134702322573365) (leaf 134702322065461))) (.fork (.fork (leaf 4587993) (leaf 91818415939715)) (.fork (leaf 466194883345) (leaf 4456897)))) (.fork (.fork (leaf 4243813) (.fork (leaf 1193447346517305449837751713954) (leaf 4424081))) (.fork (.fork (leaf 451160662759) (leaf 139105066262651)) (.fork (leaf 4522489) (leaf 4456873))))) (.fork (.fork (.fork (leaf 58384765) (.fork (leaf 70925010083873) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)) (.fork (leaf 97318524526737) (leaf 1129071441200555326253214793800)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 463107498759)) (.fork (leaf 1104319288916514748262167855166) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4260217) (leaf 72020360470531)) (.fork (leaf 138004481400955) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4440549) (leaf 55417431))) (.fork (.fork (leaf 4555189) (leaf 41743278143)) (.fork (leaf 84122371432583) (leaf 53188935)))) (.fork (.fork (.fork (leaf 4334095) (leaf 57252663)) (.fork (leaf 141304224751857) (leaf 4587991))) (.fork (.fork (leaf 120406925860891) (leaf 16512123694669062235)) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))))) (.fork (.fork (.fork (leaf 124801751228515) (.fork (leaf 5014111) (leaf 54319569))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 141304358985967)))) (.fork (.fork (.fork (leaf 54628696190) (leaf 132506789404873)) (.fork (leaf 55810695) (leaf 4473271))) (.fork (.fork (leaf 43354087511) (leaf 1183547452611514839356069363806)) (.fork (leaf 29140078338053) (leaf 4538829))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104933028021) (.fork (leaf 4440499) (leaf 51132995575837))) (.fork (.fork (leaf 99513654517813) (leaf 1134023806189564056888371396682)) (.fork (leaf 4407707) (leaf 59930430972003)))) (.fork (.fork (leaf 133606166782051) (.fork (leaf 54893079) (leaf 137997233119339))) (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 4506027)) (.fork (leaf 4243797) (leaf 140204578791547))))) (.fork (.fork (.fork (leaf 124808731320451) (.fork (leaf 50467438656) (leaf 116008879808643))) (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 69825498701903) (leaf 4972590)))) (.fork (.fork (.fork (leaf 4407687) (leaf 467671458581)) (.fork (leaf 131404458745903) (leaf 141304358969585))) (.fork (.fork (leaf 26941189365801) (leaf 136905775325399)) (.fork (leaf 119311039013063) (leaf 460154348287)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (.fork (leaf 4292961) (leaf 679))) (.fork (.fork (leaf 96216999387271) (leaf 136905775440055)) (.fork (leaf 4571565) (leaf 4465183)))) (.fork (.fork (leaf 96210421899279) (.fork (leaf 118210990497927) (leaf 66527500738633))) (.fork (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382)) (.fork (leaf 42951385169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 1138976170883411369896697168012) (.fork (leaf 4555249) (leaf 132504104607917))) (.fork (.fork (leaf 4342045) (leaf 16476112489837125755)) (.fork (leaf 56695539) (leaf 4292929)))) (.fork (.fork (.fork (leaf 127008962797667) (leaf 4309289)) (.fork (leaf 137997233135739) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 4391293) (leaf 135805324288227)) (.fork (leaf 42280214599) (leaf 4440541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92919001391241) (.fork (leaf 67627683438643) (leaf 138004750229731))) (.fork (.fork (leaf 4522393) (leaf 931005867666333557035696324664)) (.fork (leaf 4456951) (leaf 127004935774343)))) (.fork (.fork (leaf 478275953455) (.fork (leaf 7147429601283) (leaf 119311441666247))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 101717107974297) (leaf 43891023967))))) (.fork (.fork (.fork (leaf 441898509007) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787))) (.fork (.fork (leaf 39058595863) (leaf 762606125262424593148619816980)) (.fork (leaf 78624276406403) (leaf 466060649233)))) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 4473337)) (.fork (leaf 1049828770395719859609753681960) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 841863304062557166928214507588) (.fork (leaf 139105067032699) (leaf 119311441764563))) (.fork (.fork (leaf 4358523) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 40266702889) (leaf 109411541508227))) (.fork (.fork (leaf 57072417) (leaf 66526963769429)) (.fork (leaf 136904835670185) (leaf 56154801))))) (.fork (.fork (.fork (leaf 45099130993) (.fork (leaf 443375084243) (leaf 1143928535577249675704961974350))) (.fork (.fork (leaf 57990033) (leaf 4489645)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)))) (.fork (.fork (.fork (leaf 53286355050) (leaf 118209782145159)) (.fork (leaf 55630449) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 66524279136309) (leaf 4489713)) (.fork (leaf 97318390276241) (leaf 67626072694811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 4243741) (leaf 4211019))) (.fork (.fork (leaf 127008827564131) (leaf 447939044063)) (.fork (leaf 4227369) (leaf 4325753)))) (.fork (.fork (leaf 4440571) (.fork (leaf 114912724066501) (leaf 4555237))) (.fork (.fork (leaf 454113813233) (leaf 42334217674757)) (.fork (leaf 625) (leaf 767577834835439091427274276902))))) (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 130306155323469) (leaf 67627817787491))) (.fork (.fork (leaf 128107668906181) (leaf 4424089)) (.fork (leaf 461630923525) (leaf 445120127705)))) (.fork (.fork (.fork (leaf 58219437) (leaf 70927023808609)) (.fork (leaf 457335431929) (leaf 4571575))) (.fork (.fork (leaf 649) (leaf 85221748859011)) (.fork (leaf 30239724216359) (leaf 139104664461493)))))) (.fork (.fork (.fork (.fork (leaf 577) (.fork (leaf 4563499) (leaf 4407755))) (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 46734412161093) (leaf 133606435217507)))) (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 137996964618331))) (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)) (.fork (leaf 138005018534011) (leaf 97318389293101))))) (.fork (.fork (.fork (leaf 125908377215173) (.fork (leaf 65427854876743) (leaf 4440501))) (.fork (.fork (leaf 112707257475149) (leaf 128107668906183)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 4366867) (leaf 46173003905)) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 4268551) (leaf 643)) (.fork (leaf 4440525) (leaf 69827109511223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (.fork (leaf 57629541) (leaf 53332555702301))) (.fork (.fork (leaf 4588033) (leaf 4506057)) (.fork (leaf 140203907735783) (leaf 464584073995)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 4571583) (leaf 47380054034))) (.fork (.fork (leaf 4374849) (leaf 125909316690019)) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))))) (.fork (.fork (.fork (leaf 137997098901595) (.fork (leaf 836910939368709853920291733522) (leaf 58384705))) (.fork (.fork (leaf 34637770743847) (leaf 1158785629363652716749034913876)) (.fork (leaf 70927023824991) (leaf 118207768879239)))) (.fork (.fork (.fork (leaf 633) (leaf 110512261243017)) (.fork (leaf 112713163448397) (leaf 66528305913909))) (.fork (.fork (leaf 1228113899115955198962762645616) (leaf 57432909)) (.fork (leaf 99517815234611) (leaf 119311441666201)))))) (.fork (.fork (.fork (.fork (leaf 89619258433539) (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 4309321) (leaf 132507057823917)) (.fork (leaf 56515293) (leaf 54499815)))) (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527)) (.fork (leaf 7129) (leaf 70926889590881))) (.fork (.fork (leaf 85218258296859) (leaf 136904835899561)) (.fork (leaf 106115288703129) (leaf 871577492225609516479219892256))))) (.fork (.fork (.fork (leaf 473711993635) (.fork (leaf 103916265447477) (leaf 138003542139035))) (.fork (.fork (leaf 109410601984131) (leaf 112705378295877)) (.fork (leaf 56924943) (leaf 4489665)))) (.fork (.fork (.fork (leaf 49259331630) (leaf 4407779)) (.fork (leaf 4456849) (leaf 95115071037483))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281874,212692057483930019773614647058216423446,3961659608259595000986059673641,127596536630518583344,8448998237527640862274719798,8451416384296690532723298360,559878120757257931113495510918467672,147384471651,122368679916897112171,36775956588,38923702381,40534511726,43219193967,44830003312,45366939761,49125494898,51273240691,51810177140,52884050037,53420986486,53957922935,54494859384,55568732281,56105668730,56642605179,57179541628,57716478077,58253414526,59327287423,59864223872,62548906113,64159715458,64696651907,66307461252,66844397701,68992143494,170744811655,7959673704446862335775182984,1901354979466,1907260625035,127989809984170758285,15624128417435800,15575371702440089,1038482444534174224814236,303476245283290184458277053,146312696003,170726461636,150605435077,148996395208,145238757577,146312433866,147384996043,281811264703101614960239757234191732942,117857095889,133426352338,37971087502987729356439623719227608,114098213081,88065688506734300762017215771376346345883749060833,65204968779443892502679372533990,121467608145554378988,281815159004974887521045105129060307182,121503834853592469744,252573684006177816238196290913606439153,8153984033592630577723019508,8560440773122258826367439097,281815158975264327168581929053797486842,265865153430275555696232120871325012222,148461097215,146850484480,91719977986751634469926901208583196203020626432263,150606221577,1840079802634,546820923350666465611791103906910489,15324652449206560,1797660381475,1803565961508,15320253865824549,37808897559263344393583656522289449,340303219753805023871698071311899169067,1031704150026294503215408,145237709108,311057201673539447808240220712296157494,150605697335,148997968192,126769088193474859330,567164715057864448183450861143331141,133427401030,1846523040071,1852427899209,1834710438218,306806014093868873628156406454549713856738529616,15223485031092569,14634074856264026,14682453367886171,281811021314183953288591506789509632348,337644682622688423273093138116352282976,121467801659600867681,15421421283807587,148459786601,11094136962882312617121872270763129721305166317991171877202127065454,123125328636371276143,15131114779873648,69235813989854400959545846600050,4721985020816235739213540194724495855992,70581075010332554258768285503869,1051739546661867618931073,567179788214572678761046820105851273,147386044810,3693336544184603020,4615343940339763719919879950736,309730488805481682230601140518833459601,148995608978,133428318615,15025548778312088,199394179373058743697148950166381138344,233962301555045857633859777429498761642,148458738091,69927305056287634861903425376685,311059716959742275538589418610991174063,122296565148254540209,135573836211,36957871868812041734860469413126337168773559,127161046494980149689,1051739115552189626388922,8615850366254026133736362427,8398524109233535368553402812,8345329897430965788102201789,8015285767888661174575796670,8371927150906203168004215231,8068479389395420396321345984,8121673306050084797419721153,27585295333006009325259093646643650,305740289611161949215212099532488085956,38682441475266792854423040603865357403099598,4692738435204877347167925724912043528660,1051738754028333201691102,128386126751916298721,8451413137669663191098036708,125911339494,303082807403047359047644272564933759463,45110495644783211040979675639321064,15527370857255404,1041729071504341245628911,121503834854666342897,126764681347112178162,123918058929422537204,4971874301383395579727426818549,124314230557874655734,8451413137669733559842214391,121936281575574475256,150607008249,3367337155829698736964179202554,90989004122520579011160741663113041916900956967419,38802295349244358616989804337014680612606463]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4880814503014133873625978797022993794395096799542380262427223240463438028457325663662387449562810455533317140902288018439236811104536807141857633841236097762737146131378103433575211051518362729617955541964007755485016843453590213996062554816278394323768032569495340390856098122785975088392693102041323147670758049902199112026515806746082145476541903985434499652916453110660906377794699305663362838886183202363857692307515410139235258005577547500985466932781566108926289197710022586981483812919260383259214145524108276285517263708989459319693185168471635241005575832314218925394914698191808559581945460033735458856788011062893993425442121105663548382898555288371992586669236180671991656195392349239851049184636905066717191212474664239936548382826126566516619955089963612056047388295120509031080640101198688637078507996778513672912945855771142009221900404415602907358063820963450712251723069231261178001702060699842866483057168398116934254009975180274188180421616528717621297685821429332214109294861208761836877661370141834317350859421146402253041984104028560909883972872556108645130125281299373375548366596365241474450081232719683708469139466957404450734910851565414468227596154334034809017167106178510128586552418382374058952528562098282273180909153868026049810600501716690945314202769486861337093536858138085819845988699850579974031507583561719645910908870536088867185887903027934751594288738326265451163170605040677405703731635552688171510787608330506919325406048928801166525587029309778200105950155856894344053988894081662183876322638724910137257381155198145946324779724370575008251536319126788151727435926190427811201934943350111099144979541599639749244175044263371897841554926056117131624509055440385739184183306549310016644473625643334714411916498070555090349976219550598855780310309793799607614184252405167960716239611414594300595532500107672641507879860864490031653354768771135069582193986981411353783121584132691099889659166767115623813516335847770643496871928075994681685670594810523784541537598172895590461007821182835731757102544891226055202387068132429359842883348385480310538469697800099079682254365190110953603092545290486182952976785423652871112892805166708374910705743090802810960574561632307734490611101401522064508787624930772084633605077691143830083950107572316553071208836429925096727853938188828370800485739750134580377425316826979770102739088587047009844020869042104266099539656976594784139503995774593585959687597933081235648390212012287033344034153586059850610250822988415497069559245984120537320681281043149655580595476374586956096412422496639335916099531922641905187708905903948839456010753867441715094228043865742176461276548695718524233543553909902823615689944262366192537376526896709740570795346947074579869836315046865585325432299464011993719890259906354314543015427029737067859150140040027906147028675629173699056114094706140106163367150135407953606414128120554429624131212125897204317787723666174641155882638942559455973174340542590809687240116394937510962575237369155977389689706746592052700974501296506034036980753279755481648196571295801073716020337559069758742401176859712195892309230601466455089855809586868510209978337753849801571097308911167984405421215397148779293656874355095565301607926575371089040112311316904658860430124057327697298321257670982022498139923217343820905449302295072559728978107730578848906285998865255364005175604476677316724039930240721682656378180651607002213620695432710938323454122567561575636517019014539070893139652590325083657029561051075867894679767594436394)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [20402606601,8533844405090736984523903498,1870148243979,41945271053836209382297112546185741,15122317612913166,3268289863133308068728265839121,70581075010332608579074835452437,20589403074207529472151292857833917951619998830137348631,15623750214062618,271179793743935201531046476141237637666,145237971492,120674974606304743974,69235813991036703948119510979115,303082726124846467286565897874597745196,4736615763168766612058005986942802563631,536111811079938383627946955227894322,133427139123,14730843690865204,694490972544521808254545784900862554632043718821810744,135576195641,69235815202176403069772645077563,147387617866,43893531317140859200334999466349132,281815078043705989663732045959830704718,15623756119839311,121900248380509000272,4736713942984869075854294350433337348689,76006292801014731719675900597689718104484476097108,212686296972554766592216386200314745432,46710264409,148457951836,1038482426519775446143591,36347989618887512621907166960292457,24015571421208787734643801228251759,36997412994932236559293698757726834,1785849221758,122296560900822831743,1845984662168,1038482372476579113144985,1845986103963,1857798705820,140938351261,42269611266746657269405941041074847,271180036934751020713509114522490376865,305742804907268296669350351100885471907,1031694024579704590013094,133425566375,1393956765705762571727413052665206011335341,37808897559263787151593374316860079,30506536735829361033118341839622834,66770437136133401640954413290163,65442653266986685515460004385464,536106215563154927814760926042755772,1363497327545327915715291972728760599689891424369599279209222854,30506011840789485154589468643824329,3070233959825051595828614075087,8451637450077511537241461459,14836409692426964,1312285674574777629875369380464749965480667,8207659807779973084289296443001086775107261151,8207659807780135383183833690955486638293357283,4991683760158820886944415486693,52304895158828499697975096025541323457991009395890454761635389193645916928967021308,25151445798269497118827035401327358,128386078372599272193,67037232481264139153659410846484,66819355034349912225277164983061,550547291200954917733072121261822742,554116995291197611727686837488161560,555901847336318958724994195601330969,557686699381440305722301553714500378,559471551426561652719608911827669787,300704440711422201506939839118488507364824683294,15276268031677215,66749917948472047085753479566121,8345251977951424170941322033,8318655609919902329097786162,8292059241888380487254250291,8238866505825336803567178549,1377623211850386526378156541195948244702012,283144549279841255679351079270186554173,4575714142308998702820921643838,9833197860365142662722582444608522269206364668666198790983,124314375698778886986,147385455435,281811264752620426343080500554430124878,2480178047137276058304193547310433788739805903950673,4338039321449963725856814863186,3961699507091521129016755229525,4337971620718603565688125330262,3169280043743052467044669723481,123918058931033346907,4912455596463784758257938600796,36348613544293647100473241506714462,303467979844908465599124323,69235813991036703948121926898532,8451637449356935600889205605,38682441475266792854423040459743572257477478,4199311454362698736779508880231,2931588308253025844315112641385,27585869709377320450984302746440556,30506536735829361033118351235912557,37970849813664483375029323816407918,37971156855437289494456716139041647,34400759437766595860423767918646128,41540920380103152328088143470695281,24015403004543931401038843736167282,38433018487753313394195782588405443281425267,25962752096817538851017280993006452,38782482959815263049639250856088438,36348613544294089912409603643020151,3961659608259324778411347678072,2614616411533125878225601500025,4912437462133768681051288769402,4516285764802221305012859179899,321692972949234104031969997296585806716,3307908778618033211142551573373,236621000826574076888484617188686304126,3248480404358026903089244672895,332327446071478709594743429250420478848,3723869935610413541557664486273,3367337155829698736967937299330,4674761435005335321266385851267,4991683760158784831759117456260,4991683760158820886948710454149,3070166259093691435659924542342,288462110706147077643479683010251002759,3723878398533908756920509666185,4516285765982939033117443494794,4516266421989107470946063881099,4516285765982812925730270483340,4654951975344502349295367426957,4635142517454610866992379990926,4635142516864261006841076126607,4991675297235325671585865274256,4635142517454556817199781778321,3723878398533872701730916668306,4338039321449963725853593113491,4338039320564501984921908876180,4338039321449963725856814338965,3961620920271913868842934473622,3961659608259595000986596545431,3961659608259595000986596676504,3961659605898141536976525071257,4575714142308998702819847902106,5070913132336882697304813867931,4912455596463820795857493037980,4912455596463820787054957564829,4912455596463820795857494086558,4912455596463820795851050587039,3367337155829644687171580990368,27585315112239720600590357585597345,11107018054345552226680508951688139331301643172,8041882135920183016419333029,14735242274247590,1810011362215,1810548298664,1834173502377,1869611307946,1881960846251,1894310384556,44785719597174923942692205560665005,44461201043516497215909049540088750,44947978874004137306083783570953135,44461379309302662587322272380752816,44785977091124784314196519618745265,43812421430149504133847051557016498,45434994447018386152554990564086707,44786076203709068153779755927016372,44461557650050641426996599906440117,578212478041300879018697107773461430,41864438482336106327835994766054327,43000253420140599871577040838071224,42837994143311386508185462827783097,42513475589652959781402306807206842,578212002633638396551788109022761915,578212081861802091551879200240178108,4736722380576216223084564762222084166589,4736724327786591513479189408769348867006,356253467677401254324693241615473316799,146312369088,146312631233,146312958914,44217812128272677170821682524656580,44217990394058842542234905365320646,44218069622222537542325996582736840,44218049870799285927118155486925770,44218168734806821381909232891007948,139866051533,42270086674409139736314939791774671,346284257709014385277914688663370732497,138791064530,138791326675,138791982036,138792113109,145238234070,145238627287,145238889432,145239282649,145239806938,145240069083,43893095480028267547037878207058909,43893293574614250444038526504080351,150606681056,150606943201,45515886342906384077954306606961635,45516064608692549449367529447625701,142549750758,43081085991640702926038158618203112,144160363497,43568160889042846643447563874079723,44542132587345121000604190248211437,44542588175880964269109152603313135,44542568424457712653901311507502065,44867027501375695995801217406473203,44867086978116139380684467528078325,148996068342,148998231031,45029286778204909359192795416761337,45029366006368604359283886634177530,140940973051,142012093436,142013142013,42918648374063510722972253082227711]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 9909781762704475043923494349594351986287410164755445310346413140020377647519319400468890046830550331329558763925561634456260244576760426262940309352757614628313385178954966362085845959242447769863160668047098235825669988055703164336603078388412951862358144869732841435915817255332062260079311921406211698459506889269711237860859471623863204471420225164762330179039986745893513010384372086922650928108342751925243140720318949197607414808715950966856631053404955254352546314252147421033485223560819974096907292154334137998780894158462146003181149964194336319685800506197706022035430122316369099876512318203145954843389772884267324500492918977714977761245064440644615511139461933462072760824039877063419012201041932139642423244769025490344467853333319710335344104165362183154668102012098175326524394534689400061111081874105757004481583827698522449484750306802581063772040235781745543901955499813650205483480572427274713909518907361024590708026451883776702975704081173177311358043816789587976910941131759331187722992014056132248824689802766089962811458669549330395266255976376689217011755546703961272542854456482780714014560740610249910330626495637080271245405668122032693698115147936236332225874379011509481874356378701197238695251059603217679578529095620673696708126277278048549291906376505529245701028073440605920383080729808713746157310016213414512204511364207236440130428246254770460941498910973657720041105629989426327311226677697409906444902500062650739846214247239659275075614214302403942804955876344788436077074394262429259321920055567910551745867598819121406889249244445506396974782180706754821448869900763801560536601749914849109493898124931857710133211907375231113371782660250281989015860470122886510412504718866464308364721170912803103171013083716690570957677585007975564359789190683397764074976533029556071496888901994818045981369752015238642114192771233016730294745915723045682839091259392342824285067799069522231184824604917779761220021219147579871195978286077087342546973254125325973913866593893425794813311199033188237044854298459934940772922351887280919781620818669135069988236625583687420686411744119720512874020199562414963323988215894649908703467410164382457704198983518002195997543385393158640929429544407345306566915636764170086747954678693536667024252628894477362409608350745021850226447132335462723059934430431244367574071707616674312062624982334725637040840708125074933730338647190459227912315384351012593701801629162902874749198387364485420653946397969841865082678465040376615540172540176538496802122185957693462616658668537248183919283718967586633830891293979354065005401190325103145394427444006977578958173000124796288263430936931872565793628281758938947919209138372723172954629035781125445435905488834915550877776729691204874328470257725304843551046505466982309253358099088661953328280520158783497549830539112666437224729099729196333912914641486326665612245868340207776432389750837266012813498682396930978126184067555765342082024316182755756671830568981528106123460593548334499734866336906612234055082149990646861758893324150376052475340532144131822905505580240848355530995176566890594994328458315816644644535933100715735348300238144943565203854529816662350675035449540412194008496015194729135662396691179321449927014710179951430020578169150032449516247882617985366728361762283323816428503582623770442094279247542959416218620728963354196430562808400740806419785652593662215451206553141268778094778253715432714880932912197825069289574989805624054069627984891357971815325491458003415510787936927877480588292682783763774549039812485611056599745707621549122273567225203516360345354679572437110281274508062778702665356561247490476149654388159567576178760596452694706019094293902261046940750112153381389605138381161545301836827172)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4482841781572202090898263411151802995712,125503519517135868930,125539552712201344004,126296249811261002758,126332283006326477831,37197079028481023812825888270038180886057993,124314472455802131466,558093268712135992523297119877665804,127989809983096886285,8615846824533484254498001934,123125280256248845328,302755973179337369777834554690343108171675046931,36843219267795729181776880734129774940722199,37436641802477351845852608148806864606434329,554523564621892117937061686239761435,554523564621893003380777224298435613,37436645790161339200601112303943583505945631,124710789224084608034,125539504332078912548,4586521565243464228630873813984763253799,125539552713275216941,4601143073207005451210001295472451392560,4586521565253371375722615702271308928051,127125013299914675253,127989761602974454838,121467801658526995512,4391782442639704644331782232165142598713,66314175143901789397270967456828,66314182397456707098240155227198,120674974607915553856,4451598676104722037035680516110096110659,8100778310805555430850565190,4453598765664926688139461968050586981448,4480842665706300445919923415261466694730,298786750894781312776087301023970678516867601486,3049092192575986951805936803254530428998736,2967424424514961720574726897470906058249299,2989202495997901782236382872346539223782486,3010980567480841843898038847222172389315673,3021869603222311874728866834659988972082268,27422946894268903300566948704785502,304413576891686011279253352534727824481,3961699507091521096030601090147,34401264526975211570229864595395685,34401264526975211570229864594412647,281815159004980933183323050757121479785,34401264523347696187571036261454954,34400789154372610601545474997752940,40080557174451183692190109838808174,36186334530543126292342419812619376,36186334530542978556260243550868594,36348613544294975410179333151954036,3169205089899514502266808702069,3169281252668908119269104424054,3169281252668908119266956416119,3169281252668872081673844429944,3169281252668908119269103899769,38620203875945421084130078857467003,26773998937976215624573411356120188,40729594281769365617581106337092734,40729594281769217737377141439009919,34401254644007079032566122948039810,52304903301343197729159278910167855631731038592827742111203759914626794001749087364,2983762629694529639861422054052716298441862,3005544026357473576047363135114132470994058,3049100169323353699370675084865398802060428,2983765954874533514385707160238499305460878,38803229741518084215638617454737763683701904,2967429076082324593615180072895991424291987,2967432401262328468139465179081774431311001,2836744687442572381413774947629590805648540,343619473387689757902320179812118107295,1366734175297402195261932015607700364072100,4516284557057119418480484127910,25962128094038380849515685307487400,1312281020086024712950247761180644427928746,1132582020774673485057561870645615002916012,10348705592681020824292353846383171006001583278,34400878286055439148925267734697138,659893331653958006471979160826178525357322985371863069931754394804,167594730113633065239581219208575520032272094870503719343285,69909253375505328485190044751032,8533844406189608695457748154,40891873363218994400296418521289915,1051738321682768973370566,8424816769656296485252338888,4601143073207005451210001302069521159370,69909257002875334939249959605452,8615847119681389467405227213,2528404880461934787651804386036158514547697337341137,34401432883192891425335827228759251,281816538684202956582497904731472630996,281816538684202956434923952141796218069,1051739150345117590459607,8534839054684247048303482075,346273872907291947653019630327359214813,8533626586927744031986619614,1355837163295293747889716619219893668254948,300739710484288531277291737538220368965737845993,70580908382810644895949970019564,169727544830785802219418140227809533904083153980001175573747,40242687687381390667784776989447414,1048517509072986083398903,559878120758468183801602772959040765,32535322462355480378041288624575742,1393962083591657975272665940582864705295616,366887455121130308600791643515655132418,298786750894781799593531869921193022049281185027,25962752021863400093087530986476804,559878120776602071095822210579633413,297767842768886324823196557418796848390,8425041082045989695397926153,3010980567156293577258751758876491555902731,281815159004983351772886099363722728716,8424816769656296485252338957,8478009210553350222332925200,112692685562221422453917425194896618833640752834509375247127829,70581019603985004606715928286490,1041729107541934894617883,8533844848983537246489580829,4736716620163874958363874295852024075587,1048517509358860717888836,69909257002875335211928843457862,576495772315336434556851234006439239,96083385615484609559958926459405961446912106509293300861630985140081996,2464386533532305848337957360035623592648145072297295,8507248038050141200851735889,38803245693227757678420338630653637400630611,37402942344762236603158800780399956,27585225986601521151303505958016341,329669314529093158654852810641228862808,69909253366503371418209307628890,4736716620114336804020273774250097284443,2529427459355003072871142133728968144494813825045855,69909260629505039838295317288290,37212347225488673046169250783704547504428388,225978901399467791160198382917081765221,4736716620045032714592621933237891929446,38803245692984348953716414922621553858745706,2967432401262328474184094277154920304842091,2967432401262328474184832146917868686906732,570911811031784087796805531636143471,25962742118343085755980144152941937,570911751599765191739505286534174068,32534807470836656922542327879439733,11419293827322253826093745420911149172354454903,2918428407213271075427886747050595870741880,289507942946751097265197810687916360816799597104476811751969880205292890658178,42189630518902695124854833274688899,4209305654149688762115236042116,233962301555043439782256559374103221638,169727598728043317512927148927106977136077817248058309711241,196734100451948944288804873913742071179,2836760638908837119493196089317222885528974,372865735421481265808187716252683998607,281815159004980933183323050761953777040,24665990914442893041162545829457291687306368401,111085747517962432178375463102555456231118549840726582411826578,317876058045839864891368178683899636210820617620,298776765779934936625173382496860678180902180248,120309333018770789116161411038318925211,25962445012733952538744328417219996,3169243775968500065764688532893,4736713943064097238368702820807143462303,359574915797101804759550279690024588704,313862054662939795986257278021062068255519806889,25962128094038233239534298612110763,8615847119681118952646284716,40242836246230733993472114470327726,362234994718233369408034506071582578096,34400759437766595860423767918613938,34400759437766891080393138379134388,4199311454657918706149969073589,40242836246226749388602029670438326,2967429076082324603288062675563905038325175,35536663516926800410136914683991480,91513081905376297706203211578211058971851566667438620149125455752041914,2480176932252467286317623525560237325929186737624508,50309848824286845088148434454692418353976685737518030795980813292146056517921117633,317867902244478330172398832519661052210325755331,3021869602897763608088399082635996689438151,671133965789628266665849724574403182464542020757936368969147400872421311269993820308001795210938163793925286282761681,62430008556125964503911422756705921142634231415379103843700029850968440319028495419590414601988792314374965433401931710135144181112542472682323681292704778744337904,303082807224774321541270775560430261746,1220808812537060418671641630657257468498747060571596509426265554720435392670432433864486751087220196742652,317868396714636496947146872985625741560410347007]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 96368098714442459528758273403071109306665342274748574136073003550469918677232518078555188760798663665684010204168896381469261602951933716277131020507851467212869250113141782481949880996716503862640662566071069752140888198157704381742509972537732920491438336463834005462895566258773298337235088476412985564562442809861181672550605512007353972059815985745913653620694340312595745839855569554062760398277725891327385596366216018741240675087359388557621248252678164773433111371856186484820897126751038530329887364615086667726150206979355985229925585641044650329768912369953502366107232212927907459942626975831012893374974978657947697576163374913956306269659839626801131107862041082834670974412607747661518661214205427769296729201254852115559578698852583793418626175161145850726314310090608768277702708473349794157822824874866785507117412414603181988596649773411564090418729928187214619777987605745443183324677494776819848141386711373329585933494244161562485825107604553253554735372455590998208624579549939769170675942307771406198973491915925665598338836885382092276475544638931101707986509099817392838209915347693920562955841951497993037832306978774403920343568750712367568729144379130906248039889405480082655386767051509041804541382642446689524155574274961690983226833347548250431295672430844999918059092660507070589446865765087984129383983536663784139553508391681757929872638926070040672245485488367109733284157495069614279399041290304595492626252472625792103642414145289462919814668829659291746845578300661591849045526835919893987447112760085593171438579558999007343901416704250335485299273672725508771611433687447535661115929560659290824469166447898209330657544601803515458232206577243508405798187930279276857578095254355068564564660906628134346427905837923033121209164409870589902966762552805263442154097378332932364537979653744360091670770803217769901820219584241786974706147503637446178449662716145007059626934647189687590140945279572365438985008128597753142216806860809572770354610850137933105207375975216793110672297541988149773820249700191110312246317996120925382700590259106983100405774243335346474334316264970163571016002683330526889736991890480245566193258219673049765418363050973324617377369224478833736999384834465437104713890066541762012981579816886396528852684580991830053841434233718466478064560137271825579234969289426302924069292434246460996323150706165704878244959223634485384349352800979907029341332394625668948220012957148492630328766394102682465933291416518891384680488807957429531530239651857055499679361796287791884264033142243696343967118807903910913753957979778300127388569836437201014883464695752226463684836613184366804941866049528103414154700536971354936793653375030273886724846296347228135713857497891122023579891878558984564554207318446959961761145929843796700897712546774302399350824005559560043548380696343241280378251559388881311311418668362052848284939144898426076694514285429694522779605040264607868419549641675901610113341856801191010960020972846552035608223979160323864258162703322215485698511128659396616340976288338418101465464326293790329866473246441575734368706208135502699813485798800568346555069308490408346275520332007745899102341937405679077220543766476221209346481177690782254804064126066271376755175265382346788244901807345107692231350040807938004684486403946227664760591533687427726105217580699218048449073912215742577186340147295670500627142027778571675610740274215928325156366212205794514114489674525859045468539024753004856569472132876617635011860550359379964151726656165791714)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [32453885830527166342785341260568070,8589250751613829999698679304,1116259766574156645925448373021977866409486,91719977817950311044436071900598894223811517060629,1050918240397665323968698072262045245642263,40323728131241499334022461970912948,6106192650954706691718751085419825911500346727732819891898,359574915797112685091926811352596944580,1116259765843900762466087798420162444990152,8615833542823565050775148234,4480842665468615958377130349704276711115,13364085545454143600356457583201796963996733949823880140494,123125231877737223896,271180037251692689122361962511932856025,2521395088601176248318687021396449200154801662072545,25962445012733657318779356003669731,314834761338691853084510382245084911214282151661,38802204917687013895478422843031132371425013,8369199392813455729671116535,8451637450077722649916708608,24015403003335005581428613681813251,38385009172574484325894646715122055516782439176325888829925744000554069586224434316591048851231709749464165886601769027383870084978439,281815159094112616011870430549858424586,2183418504076092326793550591703039799826195,69235817621356081910089396623127,70580937397474190655024633321245,69909257002873137187029310805800,8533844848983805534307718953,173087194133193652385555768064888799612925465190351770359597,70580937397621764607614309734205,271177359656683338692977124710313367358,11505112769530528141313956192885691002401145345129552710948284897093,24442983462457586809747188646730808072246564678,11503467068347899070977799020589074489878012319489347656898936051528,4480842665627072283405659060075736700745,960866083157786908860118726081225886270143510274709324,38802234160702921163622904360303588893792077,13560244974684843428190358614485260698858672764759021033297,1676255429109109260498482363024176711849967727086376789,306806014093868873568729236397474122205207631705,343615903852027069252409709181450131291,1860304876242477933442474120970384705082980071804731204418248390988079830870169436,311721247615375135654612591479788148573,34400957516636542976307060436866919,32453915545923812704590622852650856,32453915510864815857366645963200362,46935259019867238655368986547285178687449297208255998694060967028088706927,80553924677041616943078183348073366783196692958853518541100913,70581017186578303019437413930867,28204101901742703500247080851918639551569519335303229134253824370461259634835500978539543500674,38432053344993552248673372393929582379538309,74910434220073885225934301346853932751276954032017,285804384960600704945160139231764879252,172477532835062244841323091621024278457308290488213,362233209569035489492563294073741776790,583284198750181033359967587170429656699095985520153196561536556008748237112800018911303428263263713856119227735822138614060956,1200343727941772671467634082155428746525711697241708458,1034939118742606010239790237144954489677536876380519206266013802206665002542837707817171556278,307072032952570814113705351774661449657,278528698444983048936386164960526919634233674670891431992698334159713117064290500365522879,61846334090999424852960227027473577361534957653010018726343694557606942663,413070058462885399021143727048464805673607117598806372098745669586,81851050219995267450502392023432152628568346990556,1860247875987919026312742317936435005464686817732938498424325404249826930320611294,29035346360220241619769561969056942340136103198906190515518226108600093012114731452446991063008,1071212744654099227748741645746329370748941262605059409740813016399605344278267629686472862069401585795441426307045,29572954588207689535108799401086209757837285446513351689740995497062525560751833277985474147780376066263803059888821415045412796272219245296688228078528391431099026940480475059913332735]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1503545059232971099001252252298405695211051831657875678104043789863074620817578632246815256084861383927983807714651400872952683505052163432714186906018998448348956092366775794894897448165941873747940125790613335762837642029247982099074145289644743270951622227638071043834481511306234879937665760867305156905413561103524712220016619552963907707774870045683390035484637810754374624531500599470559114544713690486985744356009798792891584901327869204736003238713109979851893580470054148131635491048737878697111862561646417017722402361309309832714996860808935211451786785675875116315310969027222018169420515851649747030016910478339505037507465262157527697098911394139427661301923522972592912235538524478887229445820918861626842179467237504701313507077348631337121376466593511462903960581709936571132491112742030482516331382033597042701334508717823904801574915948068460498140840087755961466925203801774812539853972040741244375544052124194656644760597371134670538484024130669827505289677091645905771491341681016029477746096949348285434669221862944218422567265743026380332244203556155897164064365267035698087847182477762829074575639888145081961690752879231827619099778756488748788197493406843968693809654545405560727737591627242439007485098637730837854156422112290759659736273620372092190785276029782331447198973698141159542426759710994192690363715239789289698567579828013415435309592221436153162952881004463936709575841414095358825902361331037492851270273840861756242173650638032871349027231794679441593693304257674800895125208668181052011393174137123349514956914365828651914027296792452824145815855020500481483859804563124385333022885058144105538729929561700165189029283899969992652799128622516611714867612250941238614095763849933698529591634391819319639380043313971956994924430200486297228098321494956018189275424769832851559280692007720984181119163841139029365753196004054861960348076392869906229081040275247464942073433844973840433323700872594239428836101776891384107831922039212485040007200348420268727064787913625024014181291034307109239300766440068789609540770947835748638364641346261514707214325139213289330045587029621528888189000313926328770002302782822956670422493822470872503350728610343355888272635319256589370560595384888644321424520146650526541380821729288959307891673828274551122855941526228898193372561614850187325366953595988171582165319757272931007338608267651780505489169026438612504212799205132648303454446908789318868899633427829888163769976313666954306788086550186708369225758454449349277999784870045239391385897557757680839411070574235070680098434609607889766715876965710188395091739786045849801203192331175572918044321524332708184544385784922804762915460790999617955458055362428859302616967291060458113169804656201922581092719187985939289701784460769004887760198263162403561487764576075203694467303990332880030523555907509747160122171916219616667926332252245804246299291110540879868418174816477390657012742275364586322839910664558770366363233276394243924704999157293023277990695861402713796832867270020781)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2464386533532305845092147895626632157083527604607029,2652194257668997806162215764734381902995238740145297219229975563346782516840551204122863679772459604599649382097383422686366272204271285016752,2220638290360642281013216047535344859054608286069126573471729391186422935739088696008673269953,1676255429421357812214165857122695000002494925193320647,45515866533447165894775914581727432,126446508239,2579199288339713026758921670122583738788101414197573,771984606694072862580052629642932913350359933403345721226462187288928459122,2575974496538777274951760030127745947786471915863258090463805524497362486220384322407793817022295307568827431346239285391665393439972912110006,29039387516258985724824048131186957862641445552943716887498779703324350971226698558873184410044,8776616338564697445173351971966475978762739358738947039176443142210988908189301705940564659412138887309786610822912453,136262178536884356192017247419268078022,8776599200298985976207249346547206929138169681883217414208050991548045875613098961877466193217840755394282482894477788,27470723709087311228138198030047233811211552129629023933195303437591910552224865389823694477795,1458265518183005857632057403556097376471865051306755736567105136348554807003327011961942678275629038268702781932013732071087613122237111039131850216577516,323799990860765971466291946787458424083491970323431572459788943024058908642738447376392111114939691818941093523372299532922261932882926071,300739710484288531277295364315679212853261965817,2463659707269120282523877247175402334670593573198335]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1535108689412187224204580126544968752412152736468082479087073752339375060240190011786132761745518614410521435655926841824744086362323706779472433263570182954970625020570464128190635513888602717845058083881543241008613373435477246423620505137323022273856600081259140821322775863372753905519132807739391149327026045022112339354133854791059659337633748605191930795015254088091595117239600897528402615918874908543784832235012350571930581419929515039972232058034943274505348052425312409921020651914823061690137674947710179919214411209122744650718701361634805549145425661329662101151776532954598646856203380464251860778679251431978753597451510837428578258472790805653527231959876566999707419121515696391658854466645776924612365228494197723033349646029628800251986753006359452275292511335270248184424826484018137708748659792312800032161432091348182239869407675319404931187521275902078314843545887484085353260007012856831010945419860107119573473774527860652369925423146521596778086402481412773813476931946670152784118750020474389136715575150913571334458898031121405201540669338113136228010926239651674079147665173588393210402110822583490662830512644233143864666506549408973406153882017637887895057505205177348504580304998566173640027885221348983407489848789704015924171940682196465579347230231796179916906544475093352673311935339769894665728731545346185144238434869580657558351968822815744972775714968799871357559731009738576120804615849633046940107848859685469443908108774866878684879257765533173691071691013116375480072713654767566462926207145657956986924874868886200378757157277272958317362662123386193338482774720582123501257855547758508038758046323114565660042662853385179239777030670048444435267573615522537005360075678828217385479450075893121748024022923478040767617065033663098037255607190020211574009286132475592491572191813543042617279063020918006507098571095503183365929236225113241217764571911675202969265482847239968457315368096635154664222103023871796680044774097227270936692259595180092784085415801315911104293924171992785673406038284235854510184117624613223375423838544186900655205501724651674105341828184984547339160903160952489476992270048272533024618464711978379361138984898638643193278343384449741151384714763774762842241544430556666717725959288617078290594348122585393753476405883734456446264734408393716294621631002659508560479941266576407005000910310925039330846214126130920262534241686822897583895837527348016362439581066561306321151146924238748149486128221257512963868412538957035300135733990221647462017806262340148920683940444765488997227080205847060772071370641897592388356611399780109531992243803208498427028464601384491463741655055257101085314155374896660940096663992608170495575456019999177796788944749285315249526676370736023696649904886469593253554001600471669301140)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [25962128094038233239532099051985408,2967429074622179284755004903104882909026956,4736712157835671195200899325692905659067,149024513021009330184012490262009893361534419689555954118370945655921088320618415211002320464684194495,2967430406040942752696154964602677319801536,3410846320640411321415624369355987258137824787209221358820349718207174,99837181208149500249581728456167318013463128884247032564718279,4480842665567651161519960793686439205580,25962445012733657300760559447677646,13364845814587690340936718302864637510997961252926511749844,578199712603116866558250497722915545,2967419105087613117273942953059006972074714,25962752021863400075068734430485211,70581019603987148333339675499231,38803245693227757678416944285591501492624096,362234426592839871549865009257445628641,4685670065011533731188311366592047792575981344766343851309294921942635447537132458416119044875800025150221117634836220377959602914,8615837084598515163938790115,4516285765982884989921915050725,554506273035526762797588609878530791,367550121552175152984178522314863155945,2510084923373220425679951425082609582054122,6277859095411165738428906736566172373154893040637814348523,4731700714230336321630531104202116472837100707837190157331488760915920331438580505685339232616182779301604769810845780067659913965,4762839094584232191635562122871692119897177882023539659884672857768525941828975715319088945184735128079065706262072480337223588592,559878120757253355600389289494289141,36483881088326772420108729667962233527573248,579418088756743535408657208528012520988796287336896831425323514674679488184248157011754987378536145760081540052678222314314510,4601143073355558255924246935057416067856,570896480361783624690214555511233299,36348613619248818948144110744541972,4823762012667941502515227563261044583677122497490989260883237191297165036770236447163509216143647282574017772729616259898857855770,2504645057800341886315318076258040196668189,69909257002873047104041111493406,32453915531416259787036347383126822,249909548930010603202969160271988955948,2472506591164687157612164326887615296999139970194223,32453915510862602248077800548440886,11403619067859548938036738277405297204229857653139542753082632101486785983228309131859537451623230754561446687481564179985821439134636855,90988691901198763840966729332229237421823895903032,27585275504202649700521749582060351,52380518932220934181603206337209411248152093890632635651050334754424012287945708382602724210962240827963399626387171143219188103594643868354853294152527,21520037770674541758279094470642208480935962912170117368407944266141380019451390009227214574093029024946979908038713868287650417191410556272221012,6269205882664261392171187967824812685821153943599019317672864885871545470916167307658077143775167509847211886013640113599256800310373354299296160622,3367343201196612512266693286768,34401264523347696187571032771795825,765286526758781639400822865417135156336407105221607386665279983460607903289303356300414156816119548528067006902218583990476812832154380220341195,127746201630406433809295007993299591388783844879081600777323722139654600260603395930956458005979501113415196851114105542577221154881762838281043334363415741104995588973572439009058296980210204478118892,29573724614511190014367969050545634469619489755954285167446150845362202543029849882406232048593241739008984764890438879666171651635302643508960678306128544304841871556477295484649708543]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 24002711002287055457795809602140044301244421933736532065946642409537591953231726745289557334987184062993469083439286053785259554506353699052027870152185961844769928316083298824041147119412858050041938587301798910472891035426382868539701994011747393858088316974942363722425838289818639785603600444240884996506352630026398967659031070274837189814907848483741855085981416572191757779033940389211822132387869472776386779784470674000659902931180282919814457381187956911767015381345324214721227624075095995158841503697177246430395420040258271745282524439905431618132912319882480700716758278139505932077564264446542525043135830497853299387530412096698132877700591544555177067239761479761775064392585835827146806444830894071482140846969935663100099681238418641114867081295348488373243246068836739066519043042466394861346586717144223412645922115837992455317666423990572534716001489730726917442807727614463715712160814268240579086017475678506335640600650263281255908924811129566108635771744371316494306562489351859494808534227394460076870649080651416625082426240539039264644140579083484399407992164155290557473023408484668856412293661820572864057275998595751827157630685520268549358447936005527412743533585351812023154261661413368240131065534103961338788326244626544437850787814754381592191506910696014993700016491039241340122896966499615816202048540113740731092102687331338365689277367071897770498267871484174381721023505733679460683509733464271468697168527380358962330803773362362033533262039399185673063374460070308533943523710881769537189162525692265573097785889875061272967064487414024553146159606781841334820287824437668066669287771761755842243462347212774129478332127582848604879527423643128848583772325179273176321499173727812840296072709625300533618359155665920837522668832957689773105774623236962075652105152325404518164527399862230784510893988378982632194805420792760267063403863369244676911574727722680960348849906607818561043547257622602184107281381385377402759474343187140434246522118549843522035211539573774203348293217297280233779196049477071153099531810358171590038082994188554073650879917007566820007029111564058483967181917475141261930275668189443702537427854287656003023688127914396594605126800783695256659745554637457287910228638007769172591810808588212150522782288525507439034702660050772740156165057716592094837558770867000010663933647273479428350640837831626977085947580123047826223686062901627138379407607079338910645920971799058532655564766415641193669320622873764788736482087855983918753517019620452925261578307913708257672705060490603711718689205858225199458885076744961489992075429698387619410807724303243706691850403756843600571699769595194438044297114419028622163095885537368598285775351695030818489981373776979206547251621797712155824300431773093915872568928797531716561595954110163368615708787163032308623986881824553542216755798820574425608731343420776162539999926780260250620814675818284188222541583121819622908892607230561606719150)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [32454242362094036470997618780249180,2931567749430542671314674818408,37078384138328070998413858046745961,297767842154857184857697456816582466925,90989004122527888791344183013264885447252287528303,218001829662727834747757170540064906608,1785882288252054406883970969004665204743538,367550365178822037176870511019734179187,24309140885626566414948164072607541318466510196,572760915008339202055508137424526715,578199712603117161706138072004795775,39139175329458119184285758436411974120183531995064937344163360123736030898286261001761524791756496677948008068801200907405621677104512,162052959838264197606868201504797179191132640232088420588929,38644596311985134551310096519568703732774656245833359198358330915356911449887137455741867340730906921840809747521029412361778577382786,24759336089662354283164074506463269189955944234108411398452215478127235514963001505793165678866352243340414706105597481957070206859844995,25168182872078633159098069148400271740529867499495027807360553715166345114526787837664148144892844248968343624509122207044683420275940740,1661572035295557980846965638697317937128027433931488542617037514877890890333032999998592757348866728017252615644678661857487731815459216798358917,1670717783001561864337341411831477604039400280052577325285570201283043346599106532088788966635185552151509921106948407823001739556707131696717190,1682912113276233708991175776010357159921230741547362368843613783156579954953871241542383912350277317663852995056641402443687083211704351561194887,24895618350467780575142072720442270040147251989237283534754994890473605381484263616416826500875182911883057678906772390319607944665210248,24577626408588452560526743554491268056367533893936581883381842928332075692934652024961617916187911351950224075704030937473686556452691337,25077328031541682297779403672414271173735662329409113049825367440268765203512613097248374263553623803273248309308338934802991595072363914,25486174813957961173713398314351273724309585594795729458733705677307874803076399429119356729580115808901177227711863659890604808488459659,4823762012667941502514970637659992132045627834934377175450662993980127402264139119515995079436805429629121525097700560902952164748,313496019316092274216163194526885789361397277454103650703908882628656575898851838152169178145425283387300277984253802976919105252735688077,4671454717458668225316449350689241684469163395979406782527479911548904308085892628707142594020162790172261244536634308924339756433,37572784663285785039942471425247932521979282,319665597566038551599779028770118809290033548897164179450436611611395058959510267175881649727234110595111076164663858224666008415734177171,38803229741923663077021279180273104057441684,570911811031785120832593610996784535,4736712157835671195938823138435496549786,34401264547526950503678560564977051,25962752089563983969367100667469212,27585315107403574456169878897958301,4199373111055454801342875606431,25962742186043669650280709682011553,571981209107853238670448161312643846790726734653548667708371215727842423032839654371221608761089348805546138917396709533392290,575617016936199605964683695506824087509782960409852214414436784101851654884639366773260149418507782872207890583534338004065699,20185907669662948196795862633269109125347330957764566437,36707051152466939866779939431479848227413416,2651891256759164286504994484546602033385831585074592127298883957048609307845792041498046896291997422463039263129076744630961770074536721620399,313496024868201949794154343490955067264195813027760386566706089612182575891948524174051532302973209194167088863160595434090179776405937590,1038482426398829167844791,65442653266986685515460004388281,362235157135993127840170233060392803770,69691383182590831029883487755707,25962752021863400075068734161984956,34400789154372463027592879684165053,24015393121575798863379501210181054,4912455596463226243725028269503,16633566715928266136720855397866944,160190554209719813444949550970515463617,32453885830527166577005508574846402,136262178447741791850429686239812066755,11107018054345552196965109353937325662500134340,362233209648263652449639572424784387525,20771574463036098655009667813744070,1001911597385962712688042907164116481482183,160191122384615196248673521439095397832,1393962083348150193603015755314243567001033,2472506591164674526294786343505337370932452396211659,2521099870236428206344939748764456560894065795767756,126764632968600559053,27423036036832064224478404014087631,4536115777825355249546074103249,362234994638950804198923845641690586579,2967429076082324593615475382930757362556373,3010985219048204716938787332682023693622742,2814930727371564408624263551956179493166552,4199373110760162767775937895898,25962445012733657300760559179177435,4736722380605915902956699162668294381021,4912455596463262281318677257695,24665952812126450893228683673956215909283634657,38268557045421450453143492537855272989457738005767039350056761991468970659442146663311113819163239063115359526528982727333496538373609,401224206296568807134009640817647997808856349769773499289896470654466046379922566258156,176312422495169856369609490451610932380257649838406735414251165800788105954620317351963931872526761174139201784571768735264256293805358232901980888558,233962301564949377948124805230182112752,199140794345482287699634967885259408577796373585395,4912451969686253803995791793654,32453915541088109462127916481748471,8533844848983805534306934265,220661827315511249523337508222084193787,21038361724825042713859531873088637722756866459642149374237029982532218182712053649060110419240873891406798826632860136958261608811387612385353214,2651891347614005501534046073948885912607431405669479480715329052131885020466200729917568337434035057705590872900787710282676524001267206430207]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3598137507275860861808558117549398788653076486320193773049968384317890821294750852980036226889929481428359930559657777960220359934070716978725081480811788856686032098351761700273183535883689235590668614952238308317647127513049584088195471886294227971200121506202072866435190045446805126213269750133269207387147491333495350729024986412498944960202967283526393215619181266075171951440381116319386627806683839186593278612563442102023689638588342526736184517831542969928255263938220280904212507689082739637279419745574873205457836221677818499495360824903949767233168027618734980082281113758009678117003227694490191200282742116495784716773028165315820851053887911554308764905860333003018205749407039518465922641088951517545994539805215763915489257487429643378922993965850382328660664273760430059706001496196065831155238323974007820412830234460831156893265206767075774452957307879443538070508721054618177096167036865576613548441801560297957948283360432063376158727995381213694958673678297522475777647041871500706996173037943738014920416652860108543788849410008989266274648658918336295995149013712056165727610395896090548154395493948729638694106648207644957559690851740412727057165467762983395364395125845009450319389535045484336503908928296531987017957254564874771119457902912611995959426036658357324379213691003982241977377315844444941182931947134779939436552877248076858270136820205784811713219570957718410950416572672948952888903482058867558029230907003685218477926796727331408967635076822062451870350631721654020713510207849256259693143207673001445875051163467988968735394015683425674711285927348335143416646985661894795420241297104123229398349324385265239354548942052370739101709536791146252898628129360093711597088263798030697987184897089962622612095666321517890881250039558096152224443403421751025879182359570687668328564136249301315619949565870062817133780384493201104960849930762236657196941110150411778429477755714835341912431361533094736990135957262225288451475463463958025476293790242967061993597475376056710550650934682102606901321373225926017213600023422225908920010103903654740579143211559453085440675805076179790057978729015323702311212903777151227727861367902999574095180651107665260754831783274964246634461009934465645548258486134154261733103397446692586920081795376904910724095443109520818469725094054569917166444443976525914978404841820874570640049357169491763467458171384454655537498000241444643167647088764706874325160762333262030142471923654696696996939281604590800010326755464133626729774516832671545006087218595698939078351162681855332611010793046143816760852860146487035522500852572948710722450264640667729888167987810465472518055137705094988462492575861932837038521375330568841278287735202094708864123869151948649388951596257601307860799050348241078752987131607003230623776620941810118305078276850423210322191712031248632758572242908712953055426171725228972189339542441527462321087960375261309222331619636121607147876779736367027768902238843066527105057382767124908418633997757788703216671372179148217843856653812237784427777647617715662538506544475423379668841606710194462290879436213979549428413591871161856)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [323717199973948309934133928696208499314711301535299947541047695879340333011484449943510006064707613950401901550896465918417558032609287681,39143768241304006790000530185486641249661760798064379164124771149717020120502550810323353138413696011137363252381296959223533597203975,4823762012667951353467788577718063236052392240813805323551817719648796170264336878681711700183348496677934502390526457565449133580,4823762012667941502514970637659992132045627834934377175450662993986710224158605502410586501017949421705593305164930379392265330193,11107083389890121547901132980279564563679125010,281815889647099267244372945255337664019,39516258408436973985268217720203762518716128855312806061310908863895247242680367298995352168280012054112049968849453037164973095231002,36467540884518284806429687128968093669367325,69691375926674459633988532280865,323717205519965445948986337231339194558983935924591725273881699718987130803901942645666896433104986466275819900240224359477082211863338531,319628721052336953157240317223016090526567134567738376477732531281996280687779410640511734979226349616448442632235256618931005962751942182,39027224729773807003163681639459215027266851304734685794018765286793081400518649327230451742100743638990862209301858534570344572886574,169927165933500501461137352396684325236581134616678314043102362926384618626538080731209148208577858733741068389415758984739135023,4777731363459243064488007621632321059592716307991325359394941421354493749625470247895547566725521934299600360440529179088273907248,21449921116332384169688369584634763488997361878930749873373063123632529812625495176120013114584600241349859461614021461120184833461241417547488823,38803182552382463664963701317319327689645627,4824311515542884771354599048066152121955636030475111967298852839701065891498184406295793903606736671795892237547669877129973177916,1457892611197629454608504400420611939829427496764171087267751645330163675909196103550162916257284314484183316577030462691371749935617759969053486109269571,39516262470130110217364844399870869903390512106565302830150046876921607860247122687006428282386426635967516182675755361014153834765895,2618398482860744320677272659184853187938588041435894926579347158505554760287969549102859799925686975170767685400319628941541549783826529623625,66314163054643593228988987842122,3049084216640055236460821452539610069573196,11280538137644085665926741493128881300747168591691749170765,362234426345247027546482342635132526159,1393966071032206892333433952576040139660883,2967427747260402916223941404964564476468821,11419293827322253657708513373811359311058050650,367550121552175152984178522314863320667,4823762012667941502514970637659992132045627834934377175450662993980127401896340189708181753430802143113047321029203171578887642743,39516262470130190929912363595501440449613475440145255619171751184449745232540115349000957223860453127603545461690218804090523502091898,329669233399483757972621903179025915517,2967430405716394486055687212578685037158015,24309140885626566414948165253199162035877813888,39516258407775837313780951474737814425467576940624811578839405708923795906077919393105142236662809339859313256271674312211409924103823,1631361387635002802742304345586505555779840617553239696,2967432401262328468137103725624361966476946,36957514925256699994883295451433639866375827,8207183557138646914501287572,2472506591164683164654126553410762443638145026203285,38640094784433609383586241207570411175415423663571996469889846537808288930398766036084149879723444200423926197182598666468282519887510,3010979238090566973903397581733790868414103,2945645023641746788918429657106891371814552,3049090863185712081811295537766148908097177,8262797686615782008771681946,4716808445365429601193342356142754039969710584468220188420161096095090740611033477521517175370010776435084782411247111490878152347,1392043343327236107969637190833637992338072654779828748641094557092944441896494660972507570465918775207490380803734360418117419638428,39516258407775776788602639573816511172340500852873251855678430984837213787739550155241380892786382685104879673888177872789909912264349,302755929603255983960937493284728164610081922718,13560244974684843428183712231067899646734812616684136930975,13731884477819763197658446701549087215841624126560560848544,37212286064125713933346910029256391810719393,302755929603255983960937493284728164610081922722,80553703991697422128367353965500521416641949215252187879415459,165927108565574592062702088982112045791522059105354054213284,169927331328622575644887917193975978882619038461154427405516190599515357677315651864588321420667146758819279539823223192319794853,2651891211320653339253080565776151757367674095807908994636022583039433960027422575264481165639949251587084400167793909621992468090943021620910,23238612482852622938003934053403255117115989682,30506001939687760614737651921854145,421299992245101963597774311313279294410725755337803535704358559434,2651891211276281147000691281811191318368420496746295843160249837105617572802457714117499826070081214244746518870267408452264981371502351982375,40242836246231324685605836648914729,323717188876499163452232822486717690230520080169225566792022685193556832617487513930358865487070460721905214091513615926289531911916330901,2651891211276281147000691281811191318368420496746295843160249807461031488898307560104096721811080181176075488969705525727453027157608887328680,39516258407775776788602639463710655545717783223782417821291831246927849782977522411770433794892133820103931642965270685918923055013807,36348613619257083251618719209004976,135573315511,40242836246231619887554211526123463,39516258407775776788602639463710655545717783223782417821291831246685203674326121758837033225466843812435783862555641875468885359173586,36348613544294089912403003083104211,196734181878692968323995854476166864852,2496984468690719038062409585368878395443673909272535,39516258407775776788602639463710658279847942872486936610119818323863749696598875980298944798158730945722989556945493305541103120916449,11943057294115300589984961511974394230544416138668742747436207974523763943879407110505469972133049637110884156615877046251721662555489837918349221687063584746,2652188170389136491066265784428333774047199238791798971107257970808373928127790970329528438273178165180713724088400263360203255468917986009078,4824298377055505065163694878749404970631219440932038052209619557306259812683083584607795627971179182454605891672330879790726881274,1393956765705762605584420254242048406495230,36467492366154599188501723707847883406548991]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2383244741657747805957068954928265774220816539476752418328995887259462030133382554256646760144217423093647492749698797027850823775692107828796617306867164611971074650671189468069981164118432078759573375410660650464480911781398562779014227375120041605640085140642203478864975209558797505027544620283811333119813076211413202008864199229124879885944729458389346795060470037742398830358205277333119631581448035814326772184617029518030371062953584016012124590162517473506151526675691357892639767573252574584658440973289324108612482096555514576583648404848280233107389644424620777027781971722580827513784462245123342095199591164037465061359517400979790041096020944900874324268795849148827551491165854446850147653544819327888318820177517307067570760090478261088408839495108233342450143386205301999809119217849479456539117524186404248832338692737736084210573729854545234961855135765421294491646951942922978825470655833004900448812843250380158270984984786017171581183118202760968984755885294323527567562795838458676711798532503173921367236512108222152104333522546729017922518985863939485738930767584280109844732985141231707116899147122761647156367265171214524940652202232590892864612839402522604736121719425985559788364912379807213557762674125656806466529532190535721449781915606272407677203795787684498721812048947394461328119807268738197898892221318031393020871552277554399276181848511338542949745411047613986046264217988496843444430462675044816814081077050908156440172641064390858829247066586646794589724408015548115192815555850814935096364217075036776279546281453240514040438942877233490810535253560365067896974299005743339247540645962806552344730303129083417343297543025385991635341175922415707131137940106920478072861861777238845773581773237068133512384651707198896274044221225866672391379526853265341022453136912146672641114713133130423194796402962370668272063247659599197212484872244958149168119782340625757697289623463070600087603035258838249220063352092026681893688435648975501322361886567885972837082310445329323150317496362439417340884550626495752823335016955436026960130842579162672082738636502804943909212708284304321234853736035102868486851849569260192489383977534410017572986335453174137723518828360510899803773563295021331850209428288267355766733177706751752994459838300738971277778867160526536582923586666648179313065120199121233408611603227844713673264414983025254362299057210353665446578274947001902154846632004725224204646644447608112050201273194214724757128339203471777528515018030106344989266261217798366447848282040525201582677359392085895925800766758693393769253707165839113042475736497488632082063878391084868196789513952485748481405323927118401246894993364245815583202065082345858794837532629903624420365525901672431111460773489082779470934407499205384641934125872122785738832826412368347008924753871060269657449922995842741701069952312716338051532234616229443244892523230752922793321749612043739943568249840074526118011103044466543562421569905681404773339092431334185729874192013314314364702029615495300565148886126821186861607548126626497193953507750710992)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [97837516971671304002090176826941009433128034028408070039130628536658747787412575367496419810086026980024035557926145912580125844450522430457010930591317195071727,21724293547512500674399642808949846962362361162519060033973247150733024651624280437734199191507909621577468585880165944581788624023341763783663861,36429624334420296099530252088910154,372202663164069242732033835730715386187,39516258407775837313780951474693017343239796883656681480576120849104400635801126476547415230751236991993822105126843504456365628301658,39516258408354341981781109214669369984875465717187351910609756261163087891249221698920995695225429581265945687839360465827731624534438,2651902704469071942313520649944623462754387476189290531173744194431604829128156567162394669310796898238088186295104199815653044955338659439022,2651891302186584554980425143881144037405004765744510243554942209137788969036904799888286361818060236256380345829961607488576432907107159876037,2651904884985244829134192288065545522607481891182611217660889040495754394395226968348695995490095077468668965765579189398542328894026873414139,1457900153900025072030861471747940705973427677264313015487188792578272931391621262061400470953459664105075882721700883522031138475600239443275623421813247]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8057965394289988365165781382844972499623328503590110471272904268641211412741889780858877878389827704277286229146402334557058928747668754409164649199419491315218610201234851647728919705676763767585473769528119089206997908203922597718118567989068457175284673761426837303215878652595428623377362507257964689360665777969974459992134151970058863841943265179936853214419988465530455941635559697289375617797825529191593467472888291786724733280782965154211847707191227082837954138305426752363104928688642256568948901034949431852610236475282322717069965038493725087645139829796844843576690759131044040304559789965183032014448903784593343459352422049015958576979898123784436078587865912520627070969168478644468474637325195922957918875942307727833456068578231702580115847555169051818797301413659270526351825964849456441057462463722619333731514206108780873020558550219306531714127863299869520805792464430771733526683240272647917788952373764865157392597863598257252158434238397879182894644206174417108249462993796652703964468863627857629778673853185565780692151963094820461310766392521219415520721581617054834795232522442740925736818927562581274074962951204613960602544280415788704204797541281497289182216346861540278999757685496440295294166103058400501685915438597377083587872734499076622096415746354038499984438032288921537292994713603133779946840519455543024022362144226445081637315797187421213500774884431366140111138805853314188955332408211120626962192922469693342044646692986253895398579385959121794240945767172201662280459648741348438675569526914578430434030946163087844541954810588254042901857948927944408259435426234828647832003108941417338773857112168878063763958369960866231737982958076517613386131166270469450320006501461042202480482183815360551209180977997889071153833136021671731153903240828389002190561117151323697511191156678410586507795584623031065714323230409041672182483248033169690274385408422089046493535569869894741412109580931712062478931081651188424742953181465650321037267900474481127915427677193371593677995315158327453167732314226068524355592474019303133527964306342267310918373807465013124315265679524485913588625777459548481830764969764065888069407447625124125168211013514567935560152243950290342866873020983620880426195146239481922935544763389501266754453940456309044812757184458333177687278529500520208385827204154187917144115554781102453033786264876284840136723106494140613991617912575605127332180490036045698975999051341764114947424550600994481649689883260222204219169066377482544714873955464940252520325506682152893765191852194786782737599613250651613812455521814081208943428687222886133329536478331325502122327763749122946107768668640662236828571030979785883028072712893595780348753301194445413504383523834337716185103798915341679184542392429318366839811138417019252678302138360)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [329669314529127012267150881179784618578,4823762012667941502514970637659992132045627834934377175450662993980127401651122943506546155173863742146423167939629073037648831072,11403619067859548796776846112118724747748582287652406509437851795173839462312730547304058063872054791002343468369080484809042943711224418,168395046260724173731614934113556727080110784353840130181406257061570191403505037594576477963089901741638501583074124980200632211664229696774846128742,168444725962263186826734655313261831277633708802733570053026342720457344119327275348549514251383029529395518939572722142673244705136916300720087605868,313496019321508718988967373515484203586057040859034505418119638908479994974611709311252117418882891258086868381040366442929958042388767350,38268557045421420192402733706895237959154941095471637048817002274005929675152812202596793309305489496958875774913770587843199982740096,313496035959558474050636471182914130794635854289926315051173243793009390796706131616592471197384697081662113449366065884194704832313008777,4671454717458669457080411829454985102435905895443315069435669222901114462274308565851950591083216848178306231064664649362275672714,11247091950312511912858591942907414856668004904467965088403503620750,4671454717478859291317983088068851959327220109054624209586226158182812842491477850223426833658071839546473354869736720585933824656,373681307308996950056842024213288294877643321892754927114290763249955422120425627759996040172455018482277789494031910789437301394,40242836246231324685605844165337747,329669314529127011824483075406943396500,38268557045999975294970822831804982318329069033268234451783040449886536277118442826790459267423784102358243588610207396349271401931418,362233777308130038105880238570134938268,40891873370475058345429379814433438,212686621748633803851247359682208080543,4480842340950062299950331508954218209952,28272963882778205114637059206242097507114417593229452390200580731978228391,36348613544294089948449396315562665,40891873363220765341764092290704043,11403619067859548796783003878371020126102633423528215992806285348494359253699508058470337122697789137777900555242079468663495766761906861,24309140885626566414948165253271219629915742894,271178820010007230717133407032022147759,39516260439448906976194621244059960273313468740794888339096887172727921238501048368766588773679180352207477321572772457715425748296368,32453885830529675334199533073834676,23684627392141364496916421573298886450733720247,4437086614293694133112160035513,93418765473484086840779500047201378442752715819181142097268003549485144000661970357011092585055655206963346456667085114001968349385016320698,69691372300930018442830211556027,39394260941813026127959658990567074301924262485870815981302255159616072528087526829744688876302064771065784420260537246511834910007996,11403657894712412944431091314355637016937587380271135509920413305733162581470917922973617736072993504969228145392485196908382131868246717,4823762012667941502514970651100648336467346295516754376913870969828759239060686209013694063433271691032616913795873046933035655870,39516260439366174093721148419560164502060389209982189732993267360876403103347865130130645867374424455284288582002296808514695704191679,8589247504806682855256203968,11449101955738659162497605722687530844416645569909765203279896468576559424973390624044059352871286706195853003974677998803874140238488259,69691375925493147428529279967941,1425322149944022247714385622146760822054160868679686720486555664588675614210703212558729722115106557553219901476499953768675978355398,323717188876499163452232822486717690230520080169225566792022687002807984304450642932458971596161669706508826259894020651456149917052019400,11403619067859548796784235191009575406485263346877266731083107302779901621795487282097241707539768985121533504041815188342427678767424201,1392043343244573827732450584840036060361970623398103849009168040651062947973009952750257048194928633907871248140570831708733684425418,11539962343646340766762812521233142238094087929716094832603822914979522000926111266094887809696047539269924165764721037393029373905445579,38313239094111395236626066630860337257161420,7992450722572424995883503249576250674771160156988405505166174129358833095681467816802466634569338421411473279079902744704180804437861865225459966669,306399670689087879532631686168295322406561974278159378813203533121338778169065989652064610185458700595574209754580575799338164952303248078,38313243082525767351178093281168873294504655,1408686809527070581246293219175071230914908477444176013002258909907842295988748549732031786332595605766228498494235664231478765658832,40242836246230733957379544970732242,2472506591164691140022101262905999866506894987338451,570911791224741243513593725497483989,21452970071042517797733498474858255026572781057016239641365912095737009788752661685404199059603027591356047363139984701052069356012829954422186714,24309206231140994810961018652428933074285667035,319628721052336374692892876067347664724780847515359402702939299202785430304934992811110094619815478479395794207846166409002620382624195294,11539962343645762201569634051482183523654930247222689898514504990296611032320300854870455416099616486606733689639554634145762297113584351,1392043343905660080661104714916563886866747314629682846234840955533954071122104212670991310501268239958161054687432098498881756701409,94535371519146083955258442149742047425781188585248275648630824883223604213366007617927612727000943844730855794424477956758023174327447429860,32453598578868994207128212440457958,1048517509090578806121191,11403630168015471736282495530213795586100553015900381751754658884740954586179991694112614027270769521586785562764762696380593151848588174,93418810912004511239149665029357466538512203902514424658364609100416850495808998851809668216801956299769817801068291569535213674733729063845,93418538336382744463626203383511413441335730306255927310374165600081604419502814100534181975871482400058346467141102264113258678755589727150,11403630168015471736282495530213795586100553015900381751754658884851436470659038818488044045266944523890257650366636081278273833530401785,417554255332167786072669423485700855611737111424346985005047940910651511287618319000575]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 37432942231779734603402901432581094376017174532971411507973518207151713263330979520818274373261293160817484244708342697984713723832067832350915086242372125598284420000726155614479970084048708031060104396679252014363841649199272190553678100872552750568308064929173148572352282560010553425001780276808975985242421747530966048626346481262552902796082865787525100438520601489613005082386656011515857762007901779237626750525998946465035428856224665676718791481567200890131244618417115528898970688418765456387755925622171566590958299038291527396699261219445856017780624374896961205167588440095111066102805712511693374196063375734094825736142754361274559457023444032908655528437633522335035702418486562236612643512143118510890445402683289827609686360878898768523312587352170817558008044739834396361886681989903041714655837402605859767338803479849265541488011966958202539122888175815114872979451939618296078430235295123203132432909730855240340941048684779796241128745209434599257083255305688499645459085596937242851444217081197013087298083910360323286568520209694862950981531012267827163111728142386367233820112306601598222763097430453038884866399045399241485462249861778802137742829526668166113299974526886859215122971463169730752250799540081771250972880644845167285705665833065404681518333199648532860061585745754240363468965020419800934689794501170917383257492856157790209324625780084119513881742783166054881437676355558347202354118067187096901772631752020062952866512588842276105742981726226087504189730501757587906395978504827578395055140743076632444784217666100967480257405801202326310434964036816500669130253492204224380274247316472479702978529376089592585338836006549195895277480201652063765976089786695864463981829952413122956472856287559109233394454286900570449587528470702621692484537323347638090472906112259365586233412592634634335220724234902527100197092995580096037517422891841814672085328452926461874712332025405026415498085754587478974644068018123359265017739772777145644480321902347111877485967505452575632302930501338832637495708730068952457886029343781533183113598979365178124605130044763117837964685090759130381058779159211726176068484128587483033057091888088109589515936670640956819805622872411742736389071462133342898668346376884044347020191583866401689395661853417714806519286305927697861827615354944772145898471744143576376483078080230418224104334715312303163459593899385048740353121289284461016723218487940548874898093482255779519266249252900924070958758158845532443060908157012183256361158855267411828175029928667792619197309859955693412935526535500175814528891984472082898240171051907744396512530811655220448904576574614449040210233220058227238796213028570064652293278581334015971735277027755831078506840615670538343744760558231589632128615164629454686752411252513990767516928601044703868412068368432917104160663620097387882275986176557724283943809290293728947207826730163210081531407950665129000067320779480216095956776811258061552888098226540735010020458245105048174082699970220)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [20743082437575998003526357079342770859694706843402640064149925610292401970422342844954623729254475648953784618056232479073689,166629028428035873273056884594366516888205611083163,36467485718960014197544119315421877848090013,4671454717458669457080411829454985102435905895443315069435669222901114462274308565851950591083216848178306231064664649362275673502,2651891211315107999864838936056393555280689685751388461889250290003542147113941822351534564365943399692332746070564569091543219705850783442336,32453885830527166577005508570686881,21724292802775295156229662980597279280074100709345655547168766665569202872693445858800581133956744749330479436469466604285914599579493706554779069,265862476152238097264488883459977356745,4823787628687618499339929655184536150906572019763862774432569755530810924908629629554227441157463197432650521512140046118517056972,323717222155305862900652805323888950160545753065031991616332658962156882845195175972372012954924355486769845239891594834524324725090526681,39516262470130110217364844399843990778733023562841375799265173003277029355426305226531521199861492782594087422595040057028691661792751,323717216609966474659023086167060581874651752532755717355246071399587424286621706539982418429528764604291933170009094902120120214270092788,1457900328937441834670519635594502568036366733669311358920598710089909625981050732221327462163058967798671766703275828618479212356472776701007952036865535]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 508201144970770353717240396280959622787534650264902177950187996092604175778340082098314453547321575101491968195002222748794390184696686492318525264752463624238962009389456974547939897177638016556727960578876309195193963226186050465526608923856619352392951796647244004100314450918589118840817262400331255155482542272712851518122320659877760742114765782862865131850470156420469424265447604288927673762071361466065264848006653884217188893691526023369020355202624828586183541638593484088973484257577248644685802867623974028990760678116440185234799065081415609016306237663400083771490262455113250272786135157391039216583738304528357904041572349051833722984537008017503464457176708617503285780960687842282915427486986583890403798570731892512956505001602650228856883602405139776944237682784410167371843828459200546509236923680609601286410665541938416929226131183074125481759715492715002069160161670413968442898420058676744661980219718025893795430546666662227938834078250197802084710368933886606158427597450448742279137097515001026697208492546722057068030028386652396136177045969261598746659680704803564242986681450446653928530428145521688834361581859363234629489076215595968116487002392961296688611231715137635695017673407276288999268516757768081578640980532918271460263524918051640901437604969049773900616196056112997227485368198868728604015400688891297163908281435914053146826345038880978466721318058159868517479993188738533411810748593900163567639604865438746401676837047910751531414660930169543436725292185969388519907916570880695218535002281608272290419207722142369318460880325124444751382179805414472628882829538371466933164981292471702164746989387696291974978533196523764424876707354981063202353256584444844808134649232374895312322644929702410246849422095793928346620247667316712506987094201487744071443739018091932086932595585294348298666954576779227617274656798131717196132065026361885294971079311392071194365390624128301407909002785200708838264324541240448694323587645513813228809170228356256435334903681593165906114048947110504359724152712414801658133930294781171050946262572059253475822655958439511711672845962264578485760526800779293866020216927098200237173061137202061157813798009785643692625181933091513091839972995649080871142312110326784652568630538161278156574446046701948126700352798171924564556280915375034999130589789874382578035206176577520581629250106936628813434426180597944409675200272323681849831986961513392599771229457779968119556290019458910999902926715173220160064825187130590058340084324623210777869083869035718402841745262232580120940713798101785276440348610194683990451000410718179536174560366825566307592631530638678789494751366135073819775835417165054840800193204528769100361700320589643829310219879867251569297245635886199823765795780917117104191949183227744160425515794990767631500480)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [588838136312004577943722001667479508306351054069137838800129760007339770709365593689763933627302088569159714824034805170153132,32453885830527166613062892896102061,24544234953428617663393296848005329432829106573753282988271432141225127165269321109736793865700128541134666459174240937682606,25701082898811552711559148637062678752528814768940775122019567532955337299932865964930874983969630289617951080218031814715055,26527402859799363460249042772103642552314320622646126646125378527048344538978255147212361497019274395677440095249311012595376,27188458828589612059200958080136413592142725305610407865410027322322750330214566493037550707458989680525031307274334370899633,28180042781774984957628831042185570151885332330056829694337000515234359017069033511775334523118562607796418125311869408356019,29171626734960357856056704004234726711627939354503251523263973708145967703923500530513118338778135535067804943349404445812404,31154794641331103652912449928333039831113153403396095181117920093969185077632434567988685970097281389610578579424474520725173,765283921132793231304261004087104250950093914934874227714579816146164089468501043542407576181747897522171562191350600575966036887515069312771767,4722653366777495269352516043917138962104,38268559077094540289384334861195572606767072056875770880270171361451341649988516838398600290932317542063651276640140850392387377276603,4671454717458678076269267290747312788475927801858834930628634637217573075963490744603588106098038095049049487139961075812148553404,54886070819597893125540448323430576524228296429820203874041470311467165388,1365033770605917705623371210790272931129223180317730510,93418447403905423743195923350476593133556386100448514125618572154256094910254616762676284902604802012300543137677739850122100102879273658065,21038476717252869077776990649286733516621846731007549918353241033102610928110446171081018413807885600525644394525115699670450157483711911665182423,765283921132793231304261004087104250950093914934874227714579573312552560921083353964726595820352433264511938806089388123067762282981232771966681,89162350083316246180136296910355737146521942075103,38645640124400406115873487160848441701996424475519345506006225672850124774980007911523895786653947084979488793300958282118011887396587,93418447403905423743195923350476593133556386100448514125314881906067516154942098423106973967521755373073775149565840789415659026496035596072,316585083894348520838717582621816645737174974317481258325510561709581567342774654010814938804191338663828953419412460306302535877647247147,560908521630616574638003579903094931873600956213896957285353348406996126029631439328649689486224117784348986115977568281798562,564544329458962941932239114097275172592657181970200503991418916781005357881431151730688230143642551851010737782115196752471971,50423664686732885939457368752599036137698493070116776888248242,51357334584687346899751471796724369555403689039794394193850006724174456106715116284307831515689189507224926928712467432112797859347561826846574821615547,440683358391948762343217822922720048081777066907802838925386415175887029168816835174836774382809317448423569104836678301153344760890711311983399437593817440068937992646984574975]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1024755193240540549989416573819115264904584439637169079934738963090431328877841960281079932879279152522582647341117685632286576513731825629116654855966780495321182481175392879424193436757971797219293816503490632957249080324467153818400513021018727869415153850387463020976357586951281465764019804032811020506075990345834297038140567878504041668781377133725775598332004317408499865296203327479390091736456485535103059754418526990812148491492208633077682874014793029648361991569247581497557180470090429860846515797097422188897920658496905833695857014764605012190497506424588302787458222198023649883042640714568822410598175615345607203160828748577631552066569188366316796977323340644811618619748578275708909904169936947194828450370821543285171352032519830366756721522284004243365176795544605996699288137840327209765472781916959667592816250982041322293339267942887153751111337643490010922606690988545592041349991546971310554748150270669216406862788822041857853866658149451316060024537517074332954878156493271838708358363302269791456394552089077758945761966966369098704401509787392196336451235314208778563185225921238023130479600636488104768473883511012518714687031171305511590142138686541156707977294341494252267906129256523632575733935600400349832088669771854445049263575344028379605243065554250904339873143641923264315122786570132121530894376168252037969895032116518036509440041137589707051145154074126246228405121836458663309311739289355794552245920868234802440635107230475462770665628532055588384469377959634863940497034471181350411311522710929760296606843504929577136524077657615838999571497227307944175666121044229324119980480148129451171058225676557272795872933328868756216499971109354488430209198020252982534422940091239042535499439334543160659096867018258392467471926492287349228314907990799111571448294777674157700158200320055354193195544754872386908911725412310273196112414504279695249021431107309567542238609565157991167702097011777901791554927560615471902594053227238811856048346159197628574527305544379585644467082165567308849659698723066552595195909072214138725714587403589434678514468076798826529825706485277838113588454897975213989178091708646408978833380700692883135931518233722105968997352588568824586107536021697380281845365708293642256942742097687150785492417372358716819377732691089979355294808678506588685200741364231958629841999271583438269448136300931556490535007760873252456704647517277855039932127066778532214862673111093958639382379691831594503416244984745233869869541502994668609272121961895174433836374311697663055289388223301904495982287578380239442575271052392649321340698115520913708072469206860152144789892578588549785565570533069156653946040063471625470986043978814492519192996774707858258605735253028945133580637225763036770674758648076449221068791386350899631090347089802345419465492752007475485463564091733191241712871421547107200217337614741363938558744)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93418447403905423743195923350476593133556386100448514125315015315742868801884673338010532947706685934322224990389353178790344318705941457051,2472138583946162544149767466909148903708168869226652,93418447403905423743195923350476593133556386100448514125314881906066964311826679813158099802440506298006616071489818682099399008750235920544,85173503734404319591270983127033513361586549203480103289006422,111506136787347601698704311212785071440885970621847259458633201353921174535732877192392075396831237697309351387190580554921490148142052016056337665468760,24895623902577538936460118851097169274808164037718122362421926454582677225094001955010416374966313487363717358787381756541747057184057692,39017177862834030113878524910564900479099224550214770837761144922174573491055046036212147448202540219638143290761327685917148734138717,11403619067859548796776846112118724747748582287652406509437863555750059275341572959335897520547157779737343606167700577306453683264924002,4671454717458669457080411829454985102435905895443315069435669222901114462274308565851950591083216848178306231064664649362275674467,765283921132793231304261004087104250950093914934874227714579573312552560921083347382105715729073835582863505324954563406284597826341322189023588,765283921132793231304261004087104250950093914934874227717067342954256254152536341884453448863516016526418370147053892465634738279165827683035493,765283921132793231304261004087104250950093914934874227714580605466577341911484798961867168187338872160997853480466702297332887864154833673103718,765283921132793231304261004087104250950093914934874227717067343087665930940436470397199162879132396435279402018023349087800247213220766727383400,93418447403905423743195923350476593133556386100448514125618572154256094923741172516583199618662311644037114248322967839474166497906746567017,765283921132793231304261004087104250950093914934874227714580423230192907247894499662437195569271278429474939517291193036732076664760760543586666,93418447403905423743195923350476593133556386100448514125618572137970733731552634921936751110915773612485209425971784062747707650887735421291,93418447403905423743195923350476593133556386100448514125618572137970733731552634520153194201453440524356510184457421551290116391606249695596,93418447403905423743195923350476593133556386100448514125618572137970733731552634921936751110915773596143015831794135863331851748271039031661,765283921132793231304261004087104250950093914934874227716570019717846467510353993107621248098796724740657272569537771413375575675352737302817134,93418447403905423743195923350476593133556386100448514125314889320379950987719605610324082874235492070606049948765805300006417092511646460271,11403619067859548796776846112118724747748582287652406509437868078878545066862820612241479196025952495654742073204107357185380511775828336,11403619067859548796776846112118724747748582287652406509437868078878545117874667264392517064099919509065406541033611364935823588365281649,93418447403905423743195923350476593133556386100448514125618572154255874054371517656658129738813210066861271482868234954791690479404530641266,4564356874791854226929849444462383189096954430339213574205528620474165646543730478196477760709607373609498197944131654175370094963,39022723202800836936776151489891901085663779917770456560229410895813713272841572996257332305884110067600733997991709167886752372861300,93418447403905423743195923350476593133556386100448514125314918963154795740665634044422670345505313514377766570515018882404076330814185515381,93418447403905423743195923350476593133556386100448514125618586977452547892584048323520738763237119618962212082240597883624423326162792589686,93418447403905423743195923350476593133556386100448514125314978248704485246557690912840569547279474173391818273013164196624490422406977005943,4809430484629447485143592482567026413078058812656903032771536110670643742731663801589923069290528241018688111773774576311186073976,37148398488996600898522673768818373050002923126069468688399363791129709522787892192660490094000567959022877583202032869287713222797689,306399659598408524484179069384905993030775022707082330374070217636512267190834781351679696206047719035262113345059552186239834983787243898,3022379893757611606831551972019387841087398437685980841414131877944332391366376490928845962560379250367554710453563833528374360385915,37897019306409220910608845928800806352501058808379148087195912752601015716128040066625662229442744301756558201045700948724183837288828,3066742608863544644584806598967921026680302388502246998964135146263367877517486754128139399203222405482310513589727827734754528176509,1392043343244573827731548597670742767059153111285694153984114755722478645857277906767758646319646381544435960656024348160331914258814,93418447403905423743195923350476593133556386100448514125314993076424840141727368242930833549481892864390327542345928534850141844878500407679,3072287948251786274303963427333963347749254305042745539767200510395395574906877752143565501870253762773307752250869097821295895226752,25122755451810736212961235750911705385581362232261719659535334616158619176594352779624911726792500061976261337978033471513179683054266754,24577626408589031045049242894995701984816131211746231114324216966773139710509304337130268438757177387805689446773333838063028731832805764,24759352733128636779926208139528632253247544043650491995848001527802957217119000127876991183635165506230699973704448060737375302112618886,25077344675007964794541537305479634237027262138951193647221153489944486905668611719332199768322437066163533576907189513583296690325137800,536106215563154927814760926042761609,3000198536204645087954924658546243171459906941082974308812768041299415420903931485944526167311546133742775580765872604953742567123338,3111105323969477682338061225911966519597364424098006971819587224524000273216156510866125143555711716866671229204328747826901533436299,4565710882679928853622652704992061312379282960231095163212928402369086448205630252910564204509890520441687276644161908269016787340,2543598056110402277416355727770060643939136573332722674916308323583055251299976346809160153631334203638034383100569300012951927636965346879889,38141014239491852618252798615822425035292420222752417380882656893339612885248551176455826232960879775380405546925577761740578583849362,93418447403905423743195923350476593133556386100448514125314978253228166370924585306665566464563799698883404288624159899849509957654290737555,14011172777739714791103210560164662111042677606830723928694217088343560175813617218298670577022932181220836616365311496168927467831412982728884332949,11403619067859548796776846112118724747748582287652406509452691277540072795020690809652088080391360836641414442622683694487174276324632982,168444725962263186826734655313211385625933818457815069148712103437210772929422926667292273061301418558769349948677952081767739325428776012628260661656,11403619067859548796776846112118724747748582287652406509467512662974692345957812663032830841458922118370844053606799882650552690318354841,37148398488996600898522673952298262329208644054935140312566319054854908656250382103640949587193781791730335353117411937815887553341850,11403619067859548796776846112118724747748582287652406509437851795173933823771570131867538595933082237425058830926819618137693790805272987,319674148472604850123552208805340665008177950100402360081706897769865678264319866983957033876566359873077084733459165036700863695492852124,1685959578920825248224395921231410445960697434863416976593535328361419224644966994618993236140636235453868787920895941370948119591238565967800734,13811380870519491288294788337457899467474767325700165775039231042927536384529152218610970986426868695066607692773541472303618797387938532469281761696,11403619067859548796776846112118724747748582287652406509437855414118784735403946159164993870786003816343822461101591196334251712666773921,11403619067859548796776846112118724747748582287652406509437851795174257343132580324868580818469729544648946906312673804135085992403118498,20562100337190330423185382728663499221732264954421590358864810537045554083487413142026134233605037160235207109278545436523835488205639541426596260,39022727264576605172359886675093401004178826307148407479769701511572205267457721326105312838099889791066180547124625525228596434676133,310488127422571313243519015804459498425793461081877360134777766962167088385606107160300501325805832305374109986864714816184495292278745510,93418447403905423743195923350476593133556386100448514125315015302173041484332554103988478071229173931006444925267592169510083499993967208871,109484816913102359272953596337067110468334485536313959277242793,10015334633335153880094229155299220450830068453523871219275574236193016119110501782813308360994118427587399463997741876493234151018108267618419976619,11403619067859548796776846112118724747748582287652406509437868078878572081114553265662968820980969881159046384536232879666362390184831404,11403619067859548796776846112118724747748582287652406509437868078878545117878484036504735675348373393440222637648648562419808172463204781,11403619067859548796776846112118724747748582287652406509474925168145887720702457566201920621627300752380651574757741732415970306766776750,39022727264576685884907405870723971550401789640728360268791405819100342639750713988099841779573916282702209826139088968304966102002095,93418447403905423743195923350476593133556386100448514125314881907876988553439613046743742706425431029220191713165150893336798494321876773296,1392043343244573827731548597670742767059153111285694153984112767965607588041178154939332315925618462430935746636287185339678158072241,93418447403905423743195923350476593133556386100448514125618572137970734149474596604301085646850567307606336565226107371100752638227458927026,11403619067859548796776846112118724747748582287652406509467512664962449268028680716554593035934812567165288594300913763265528383567669683,165053854636228274050839113903661048120631421607562917088760534665921732911100083076301639129908914604933409881176606968140416426928246542506857179573,11403619067859548796776846112118724747748582287652406509474923356685880582464921206073387598669194661764600504506758676368002084247808438,306363914333941548940367716573391604370821160525003266020880973203654074510830616611196144450725218782258062388166792133007150588308335032,1392043343244573827731548652752789859812949765364443808576330297421038058436991598610478482601135372191946523951088243020011826948537,93418447403905423743195923350476593133556386100448514125314889320379950987719605610324082874235581295366909396192110478344838272181256432058,45615393958617791754985597291549906327359505843239746852969612490596811760926745257914699948466053245651636342471860483631547,93418447403905423743195923350476593133556386100448514125618572154254438437157185614652506961656119386733777510269276055276352662608610961852,170697976015199678876666459390019432221835643679798722972997322542265224854318614064548115315072363184009890916362824821652058635310265990141268044221,2618770760625307348273366733958437282553657229490948477062794239279432602714198776676771656394711003506029382542497247700275008540742235826622,22578819916775698905792439200786843478773363435631156636163192612292509433027950641123456717935275062574389544434718984470214356657875391,21455443695106718961344178738527246380543162534901588088909516233638341610583734137971070770055085530793788412457584223329632832830960537012644290,38268557045421470626970665091828629676693400199737564021749405037827821047288594946179426748004374181849996060194211897133327257283016,313496978666576727354466038465434419208325550689085474747927297977974186194777458574753907541561717307854216199839302672401644069786331594,93418447442726185885785228322062028644693963209880154110315802210138297335501573466056196576552804169762555652049992004718847051835528817113,313496019316092191553882958242175209433460488993903689535132671863797750443237792899242269261854649141138751735629616190367034478877059547,38268561107775743530554558017006482236844115422646185371323331065645028271734591156638439799639563825823690137743123753691115463748064,38268557045421470626970665091873426758921180256705694120012689897647216317565387862737153753915946529715487211339042704888371553085921,20458398077111342829034119327839690879518861983761246690,2967419107278430314271948121839390065535459,93418447403905423743195923350476593133556386100448514125315015302173041538265612680172539861027838510581336304363339315609640871797041768933,10750244246116578343970461430548399188575758824,21038363585986534302866061360919248622877345383540332054569563348834933513949207518002186476529763722636075282702420659930900958731446984233822699,1932500055281543702697138460826161271670334319101203397864137386621619045153117338402669140550270700778172825768309414390135478541190805486175976943520805140556276949953017,13437687242533721318403664177738853269229781949537259989500,313496052594899552199492216525922736398885509171004523809546529777034572955874168318672417541269683657706703653208186353699505631414823422,448722618758483035471574815584858784681333971668084196696630524561106654046719]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 14205406251883982744187436990035439857616494822487985162211716290315773399997767697769923270781056166299957711715144255115485074909286923018812189160263471232820883894803248523047432057244357892172698981895068152528858105393683869528399872952448673987256626599657396544650100797404907474733263095225376599835899378192340297024551415165336961060019434824707587940643637486774124601050019376227688384933798372647310620958728596337697243411510755780275558142498564486631665933445252179452128559228100217158397916158166711931464579623705703639343114086290612182886625309575939957352194908873838145285300400154981019844757761183688353038021658032542059412630798062641296940243708401492764495930754583714093985241362279656775765780287085698851756452119319204390867474032533007200353295252819448251057723829605632947153943818272795806990711356644994163742176470725311128677879787786353349143569476728147697817710568053405744910351723155691719602930405500280870707996199817751299903543824933932077964430765364461534722090612746005518013246488514816353729015020634479489943089317911103408777951501699050575991509437724625520733414151228882512017397950113364928605754444588249502352106657449457245557004685937616251537877108845054442612476595803994322677419939193841070023747711631821857858956241359612164345967720432950797794209657714180128940727055174387633821576324193024160056251043709464396348148694522777677286182011293192542736191872873839656592243936875482752533284059659268521843806763181387590025939458014663479737805498267449727298690846216983918550948942677560408121055947532453323831113770278067063497687647227146077781160662936029189838264295681226898848153062761018661129107338878306382947923875473587746755099410149817625693057226575589683077921254975473912335149424295579117793795853842819529224192365036400101517234148009727411932316500099894534150300734805002397667862613935113028530852888901897351626627201874474059011394165165924881376060049694921946975961595810079182609748703143182077552697097513966849730607099385962963209959586990799459097808575555064331010790010379445327527157012430554341677703403220812607494282829285069720559274263995173141586459548248203403360074455181973857292844224853682068326529256954480324225931442980193980914118090497757443476002475567726416551939411871241810131779906797630573624053157401880387338484271052042344185674577734536468565391142338314353407088042035135611624106516191811810942075005472151506018734188030111549608957903639610684394002847101867442789567243516398380644275709528542395655303990412296026864437878355790923091129050026286813569134208765422053534740724146526312187465068855395204281009346242597306341567776791131455399979203747082725240152675183645507161740575163831924458511290169121477354732902321138102745610296712590904119991308485191025893689851842923699538002287933501432325547861399255891305247591707883980472139239318082708108950724241898910757882715039146362990505489688378841665417820658367348895356096934086328608815887656737691336874882470081606549081590137616528832721808377076095897198425341105591591856249119104707978668589833775759228798548403680764465847139078182540774007074436699903092396996029626002456912206157543427602682190030704016)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [21038452899928975747040772061828761900507553541143149151626001265457887349118017998785973303833053481219302098625189806933506558736396838806596112,38268557046082607298457931337339374852169732171393688602484193052618667654167835768627363685533149243968223923916821429841934724213265,1392043343244573827733352425196304803334829350895613831496832453481199214828939747580168794609338435015918967582589869788967815195165,1676260544810931056515026775153643837512777406735624737,6824037975380993769136373131898683542993428368595677606263423231512904303366880037594036515950897546897660599187456186842590168986843073115719346859139873745449,52380518956614060655239348002442511486214975705599199022740860938774439193950743342911963322963616473716834966265173952474480890858813992714664706943534,109478932124239123687034596447478268451062132796759971270666843,24264604741408547612135159996686886344465263200,313496019316092191553882958242120147547351391021281522664903497201147844400589523650685294017113971528362901780562238664211245576738679552,20251759279686963561674895653440960276221385200598362884,39021679390385565372212760848612163116442011688084470252581516138320499947748702540475303859961069904462054952211780298130519062850309,21245665339494425253566664186576256711712255095675342587515556198471946934954042080110988138966761206081218800779233793267771747880288480705751814,65442653266986685515460004391687,169927165923409891080511307910195355031192474622869031308746063919853000364948257182296092162773733331628781151337596963151522568,1392043343244573827734554878998685005947508764961169972054848802946240274602741880557593285630197114538972381469762871364920165903124,93418447403905423743195923350476593133556386100448514125618586977451112234977520130894118233959211104872639120017725186247165682785938680599,174044490461138331677218113016432694982346793743772406476927433393639102819936263795119468965165321011683199709996685089735746838349710426446705568536,66314163054643593228988987845403,21245665339494425253566664186576256711712255095675342587515556198457125547531665607096771813006430578710127677658638414161479199646135553026534172,1411860555774088471086608050291918691748131981564407497330864118721441452099597125332368284929393748572292093541238395217350772959382045586308951011601186,45780657950815353904723576118558099087316607013980817157790774689415413208735823094370997251075982066863534145478116323207972,281815078301197519606194828370069695270,11403619067859548796776846112118724747748582287652406509437851795173933823772574517191044083270246809552839219438095766056970645898636080,33137962547701849449768195852431352950598367452288938838971866479792402451341368605464253601416427244153352215499544595639142,2568159390237427233209409179142493379495250054158316130200724240655270686941966068145782202821930175022991913628669771836916523522485173463956,11403619067859548796790391904931304849528851839771235607847321876801061601700082543126246223535308733883072816455435179007244116592536474,2568159390237427233209409180375008618674902371757576011828604124705506520471651903024213454185587046880053468297811328989985263278672111053750,6359179677221341234250715509860003313886468332161541066383692307671114322548394340859826891378267451329323898131166940548463099278164776124210259286597576386625631529983]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 10884180299058292694452856507200531628551968935167864621118951743391969562218559903606939236141144734376713177202212881502289425607148150389977897083265599399269101388307898877525321595181017339684452379788486185753896945566951625700602461422816544615167359822066365824691249819194898777260840659999661118952847451286757257075292032009608393618490797558166036287792182990620265099570453461722403233014589407129080637951090130121940574841747037380501070808810518016946690048835286274547475257254211521258715798656536539854763218522055290973451927096699909961725004251416366441859452493271071761122447628026632814240343175318769092211185163137463682083794390128167097427897587050213469237329212212465484264618552696051420750830512850094529906168671825999405183682236737574996410129810334985219101200434014884253414703417929189642386950531573843361085382024127976812590733959524471845104203123020490037611512862922121527148060946188874189865238131379385919754441101440580512097235745504649809235540157830237654510193111352972582433169573133437685456696106908395425484036969327432224744950099185867859173749510403806352984741236318636469964111202063614984518666464000806772187894854899488814356510482746303350908098848174722622338884029365259558287896295536068079755218440084117159398455321809265528501239779709171927076408358191822128616771798644403638107297760226660414711801481605961362167104162031668966785534915978301012044778812838259751786328664376254871811159801854954572498349953183526909119030277953015383854593939080618312360427371498717803837387968630942972443082221411080845806624856957141840730939203314725465509853583030284777981138719208727098439198063577506513591507721865162905189746732922621015163040297230793908199093484730165756555218064770815480477647333437234908897162425170639473622411740564239402387969712120839580298169698623752459503215779409075041105225395137300356610419353755971076152787716926828643401252381548691878347664683180828800243166621241103922411569795729840638149143299518125040147928820617781607041793352958934274082220755763575979527691986638733050071959581289060267446347382779300299729266205424250080583153829759894226668634151988570458726094788501978796099783191787067450923156255164995745146170773481869155197536682276790136952171651583548535967707005755446451170556530146978576652871947898926193002839992278500455923666616560294016398856975513698362989325361689897024024767508848494386804871280817393100955932183026945694000425754634729887808904610135509679708664708698867226767225652883453196389488493749285717912824882107445054688782903935892032096690243988805922558530827161346726085360042984604769655820789553238965650525565586934051856160811781660668937571674226637027799301406603408015723511429416290040515999159002933764084106507684836255638996886145069735302638794641119511882783159674652434736751395350394490690952663591569267677663060330896704931188)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2593465007262503082710774436837921961878937389608806468202582543756068486683669856907437269085953527155135123452191648111022563385895924378735,2967419107278430314271948193896984103464114,4671454717458668225316449350689241684469163395979406782527479911548904307521934269668495494144291084180947464964938311960774159541,4671455213351531192694648195432080458030594101430939738823053856445367403187716515644962489882156086622941297795517713477600914861,172346259249766659068189459264150230926285642280811462076521498867363458508251602213423862906420063485845304925112911011252824316307095248864496692658,4671454717458668225316449350689242051600083836235877648664047961705302829252017005808411971268699620434833989046784815937938894265,35121130454072595246623941776529666070083581501181782496825812865615619825050302642939821232735573098696125851574614670552506,38268557046082607291069603906673971731833165413246785037153575602297089402145990907424053870833945848822560090793440711591463187754449,167142680145363,38268557046082607291069603906700850856490653956970712068038449475941667906966808352932453213220757581603051212930819268941346202824191]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1058019406261637316964574460803375195980932241136008709385249693328181245486844292087100639363285073065139702757233273611602728985283982646521119347088226067764778877708088120818434754403904272195639198477482200440609565460684562598987426995035512348773632997414376331179928756825860691041457774551527170013680703436307094886425533178081922159807851598840471992706719905701102217340620239462917386888717105764704120931388158188705066754365876542342663647030608470057460704549385756626265036408937438549934523207724266287905710886334254706120473835431206611403026570750296728586636545449198741706501698008979150924288776648105811423637193567985848958964939844780006228643131879810325552596874586653588365262898677235808843460883194645040644244435789117245474952091719115957245622113347106288386735526852939376615855923604176806479544976350431065551052334041984590651945816623290517118968167468491713014916737716092552563628845555434476924034754167994201459524910833748831600729535114900843901807384921441801602831364938172907241216785905600646027245316365597742170920186302348014761227842461277028703568739696679570523578164442415053363573257949978132584656311764600753781856565711415005317616940819445464955898067052740672898805209491294875354130044033841292647576975450085142960374097536920055178134318759645381777596275880725974896751941506994578310450066766713224157785652277908719702356284034239754295005810718767482836310891797843578143255595672139807018457233401476341396246744548717931274449194823760580159781499763207275568281342197127231022101084657720286263675227861208621409852588003037852609510319621676295623304953526051304694311050991045814696939447397962124441537634962993226475205004266802370206622274645811753477425545113234731306251616955474781700704107813903121622786930855373140392870172111666667628054312135181154602770644035671481802183576803722416392453532054399701068205851212980703261915998151098622982314242197544955695314252299633237979430891724916826444399221220521623689360248890480759031062515704097376194600863268208769872790865801149818454857043190500714649059702443427192630411553038733787109360987818972341832920639316108116436617810526853200235256438832142636556891903317189800572866183582683969138693853381148108067611415771772180432323117059442828065298082304766299551182965865628123178028699479129064442127218836232200033332801640006187247939672078766873414424691677260482869126390914873784532111122135245207404010437397213305350431869717608200056394906013211300913857852007677648388399535991676552543391571692392721079883449346237190304410156625728740552954869946709777943267765363175194744084252368480451769624052398327318695489594323056276128056110573169432283941852404523275452990768977418300318147201985359352764546841125392506941372484865076829587340656187278553404731020206986902979213284029862848354971967700254515611190308)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [4763516015896283257153706824205188614566590751627172590351091967042667924074224407868587256300714604478064429691413928783032463108,4451598676005686833892850072127933624071,37397938761467474235884731045391250583312202462853292180164706953385025440490398498734087790549940521051642792188559190752320897003272,169927165923409891080859933138293931836862142487137765797844760371681040749050915292046811364548321415129625236928965765048151817,4451598189227856346252651811002845867786,559173249712542172065754802219508907894051393921115719084731145319400810827636122045858567808819865161624059184411881966251787,169927165923409891080713149226870567260119049949838432233633780212374270610006151372494210519724381487908656526882451291786817294,11630811632073368033059069654601417793728401180284596722851597698702765685984189092656216453039901847912717197117725223892607194628206356,4762839094584232191635562122871691953015042059352389018281389761007638164666400309154016750471349031149592253686973537976320110379,20743062246509996469788977469067912802981631625975581317903319676139013427618999895627271541991570659455082482871509041917925,1392043343244573827731548597670742767059153111285694153984112767965573030235885543932519984120996628789428190419930765520188515397611,25077361310348381816811477655826105326093781591314665597742727934647424942122457823627998797060925357849347068179242407775919311792746481,95651750316785735332110958494198285899556784439964040962146742593740900455205527105581301344086255351144458330732028720282108780287279345650,926867103676214244697816839888758796116731248121750234176779493910697232109366020078316539000771834918683931555288590802188377073472699643627688703085883391]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 559123996950933112202073457454331242554480428512939372680725178042526569584505199368184763804300070757555410491732625634199213969348545279165546898361747517066643830369433769650203535523054538099552502667592643733231687304864545557790508230339962501747641784058998838175396470361532801636996275232685683841967145739271908005977041753009928663856305309010850764009891793426933951556615232111684559841718523204321963554884821616190343959298879105410509320348945479921070795191934498925088967819710902188090479036830400590733451735973793937172234293414158492675394320475799874124292974809155072755444905266580599097642620988928624655009075605448662135516113464453476982967063099703422237981934987638478006430899912671465610283593758374023041763455159693458555190379504562222678672786584753274711204343499987384867679415801048058872121713113119135719511108093619140977200751255040792277596401471309146265349453730612976781052303671664400540664502149283373999700906979767604802218059027148513607232203559349427303664151087275914051519628515048534420801916423228635207811379316000672471283539937904855062918339651697139229632455657838057988644495802254896223119222514077256897514965690200222683194970868708249592166027078827438839715622925652968646434895476924179271978131939708181077031499672722473803176159201771648179579378365777001629923511782618967043498774886365564402410099726063836963130706940792117975049872833628561551433324852376334825594096008357818595797485937061546013479840928525541119528317777288702941049739507564185742003973187091245523472660213017725096987212689883087325617295292502610842304653965224338960381502162161615394565991649829661420524333486312293888911351925403667935141258621783166301396794476813191706106161552894453836691212243503790678604870056374986029334541171578086783026238050806153195784005023235696472368070942755426558105024069176516245410557886726216821569271641971781145850098838137747187236525133492306313372298585213627373202069179501067658825805676932711657320333651375521805220927089711321138482567880608396040702884768791945950574468257123432275409041266558224412030047871596712021995285394692760447810089831868642049978264510337664226609179002218827862567603273629902904448414459755757239355330680748731548489684863741990784244250729777367614123074205686485571748320021317174122712901728565610195103452309134507561868981100756270390808019278222715692902870032672213031098005004766805903147757362250920742100302407164770795742560675225325737328548184368423892205240347164994727623294915881692231973933034222347635435140248076305439379102307038352141756644641145699538611893349050351277761312353277783049359866424892116202774890729545796938858205328044969270383707048843243338271760177441708974358524474238266198683298442946830858580909962771515426731494899832629138030069634815252322581640849930094429013820885246863011310825786264947475452101216479150)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2532112090638427303441037288704579199582718704342722328845616662812165621262395976644428125698591167842712745248760639651]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 164 s16 12288 (Replay.Compact.unpack 164 12288 4923356294106324652425879054150674927880791278395359556210380734258062606258488256170129121200323273794827526095197886237544223511836372683251163614910086104945389296762332214804691968492571105285723614653254865359781120087102198847133991367788768859165872968723730358176620602204105014857548280261276280281270722653107863787500449185339171946780744169792656292242445429699449410765344909549500655800621600185025084084305020114222616479393572338551177067319603916448748343735022040331365131663412095283580954285834419881483764021492119760189975935457994354899290337772432556623287211927856834375951097966856883784451119371995002801212513629716361844938912665800394866994445616631445686508977052095403167477786551673947293829268660449606808014751900320097030415125117935884083442509352435522475314279817829864547373174933139345723615901250008724879372200569332796391688154839210567783441201655056677299847003792747363678997352336713203152627437)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3622036725435259302022011280431934693036973941589256088123708287903334400616 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12451
  rw [show get s17 12451 = 3622036725435259302022011280431934693036973941589256088123708287903334400616 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3622036725435259302022011280431934693036973941589256088123708287903334400616)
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
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3622036725435259302022011280431934693036973941589256088123708287903334400616 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3622036725435259302022011280431934693036973941589256088123708287903334400616 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=29 ∨ z.val=30 ∨ z.val=45 ∨ z.val=53 ∨ z.val=58 ∨ z.val=60 ∨ z.val=66 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=145 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=158 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b14,b15,b22,b26,b29,b30,b33,b49,b51,b61,b65,b67,b72,b76,b77,b78,b79,b86,b90,b102,b112,b113,b120,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have b120 : plus l z d 120 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 120 = true ↔ (∃ i,(z i).2.val=55 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 55 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j17.mpr trivial)
  have b125 : plus l z d 125 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 1) (portPin (p:=z) (d:=d) (t:=l) hp 60 1 ins (by decide))
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b14 b15 b22 b26 b29 b30 b33 b49 b51 b61 b65 b67 b72 b76 b77 b78 b79 b86 b90 b102 b112 b113 b120 b125
