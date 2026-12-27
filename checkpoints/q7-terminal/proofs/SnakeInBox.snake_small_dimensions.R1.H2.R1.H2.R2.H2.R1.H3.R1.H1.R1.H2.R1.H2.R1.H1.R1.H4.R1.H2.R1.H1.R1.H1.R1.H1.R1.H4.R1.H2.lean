import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (.fork (leaf 4440547) (leaf 4489617)) (.fork (leaf 101716973625397) (leaf 39729766433)))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 131404458746023)) (.fork (leaf 66526426882121) (leaf 4407807))) (.fork (.fork (leaf 70926889590849) (leaf 85214231748627)) (.fork (leaf 16084282273381965851) (leaf 56007327))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 44562194537)) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (.fork (leaf 56628540203047) (leaf 57842559)) (.fork (leaf 130303738880045) (leaf 123709890961621)))) (.fork (.fork (.fork (leaf 70927023824959) (leaf 4506053)) (.fork (leaf 55597677) (leaf 42548682827))) (.fork (.fork (leaf 53418339) (leaf 130306960629837)) (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 139104396091565)) (.fork (leaf 86322065858587) (leaf 9328181252))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632)) (.fork (leaf 4456847) (leaf 54516201)))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 121510599237829))) (.fork (.fork (leaf 125908377247941) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 1000319630567095617528907464724))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 4 [1, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 41206341687)) (.fork (leaf 141304358904001) (leaf 4522455))) (.fork (.fork (leaf 59930162339885) (leaf 56318661)) (.fork (leaf 103915996946589) (leaf 689)))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 113811198713999)) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 4588029) (leaf 96211495673895)) (.fork (leaf 54225993848) (leaf 135804115935383))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55794309) (.fork (leaf 4407735) (leaf 43219853397))) (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773)) (.fork (leaf 4489677) (leaf 66528440279127)))) (.fork (.fork (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)) (.fork (leaf 38118957065) (leaf 99509627953189))) (.fork (.fork (leaf 4473219) (leaf 34636831121435)) (.fork (leaf 120409073868827) (leaf 56728311))))) :=
  ⟨⟨⟨(monoC true 17 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 6 13 3 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 125909316427875)) (.fork (leaf 114908697043081) (leaf 54860307))) (.fork (.fork (leaf 95119231787051) (leaf 137997098901563)) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)))) (.fork (.fork (.fork (leaf 4440491) (leaf 139105066770555)) (.fork (leaf 124807926014083) (leaf 130307766132963))) (.fork (.fork (leaf 85222285795459) (leaf 452503003883)) (.fork (leaf 99516876496949) (leaf 123709890928797))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 911196409186092210184163819568)) (.fork (leaf 4506095) (leaf 467537224469))) (.fork (.fork (leaf 70926621089857) (leaf 85218258280467)) (.fork (leaf 48933166948361) (leaf 460020114175)))) (.fork (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 140204444672183) (leaf 4506029)) (.fork (leaf 4424189) (leaf 4538837))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 455724622579) (leaf 42817151055)) (.fork (leaf 53598585) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 4506097) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275)))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 107213323526147)) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 4489723)) (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796))))) :=
  ⟨⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56630687899719) (.fork (leaf 4588005) (leaf 55450203))) (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 114912723574861) (leaf 822053845287203943693542834244)))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 57285435)) (.fork (leaf 4407727) (leaf 141304224686273))) (.fork (.fork (leaf 62125695672337) (leaf 56367819)) (.fork (leaf 124801751244899) (leaf 54352341))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4587983) (leaf 62127843418129)) (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333))) (.fork (.fork (leaf 131404458746027) (leaf 140204578889951)) (.fork (leaf 96214717030447) (leaf 70927023808577)))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 43756789853)) (.fork (leaf 4407775) (leaf 94018647187587))) (.fork (.fork (leaf 139104664330421) (leaf 123708011454609)) (.fork (leaf 4571523) (leaf 4538779))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946)) (.fork (leaf 55530505183301) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)) (.fork (leaf 137996964618299) (leaf 4424185)))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 58384741)) (.fork (leaf 4571561) (leaf 841863304062557166928214507540))) (.fork (.fork (leaf 139105067229307) (leaf 4571585)) (.fork (leaf 49796268086) (leaf 4506083))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 49 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 134702591025205) (leaf 40132468775))) (.fork (.fork (leaf 138003407790235) (leaf 112706183635021)) (.fork (leaf 1020129090227928585098253926428) (leaf 70926889525313)))) (.fork (.fork (.fork (leaf 85216110829595) (leaf 136905372803241)) (.fork (leaf 136901614280873) (leaf 44964896879))) (.fork (.fork (leaf 44535523156041) (leaf 4424109)) (.fork (leaf 4440533) (leaf 48930482233353))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4587973) (leaf 55614063)) (.fork (leaf 42682916941) (leaf 140202833862871))) (.fork (.fork (leaf 53565813) (leaf 4424177)) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 123709622493337)) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 16480603444543774819) (leaf 130307497500845)) (.fork (leaf 120407060602907) (leaf 56548065))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩,⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4489697)) (.fork (leaf 54663675) (leaf 123709085573265))) (.fork (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938)) (.fork (leaf 51407077454) (leaf 4473317)))) (.fork (.fork (.fork (leaf 4473237) (leaf 453979579121)) (.fork (leaf 42334217707533) (leaf 623))) (.fork (.fork (leaf 92918464454791) (leaf 53205321)) (.fork (leaf 1064685864255900868649226977326) (leaf 141304224751841))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 16516610251866202171)) (.fork (leaf 461496689413) (leaf 106115691372719))) (.fork (.fork (leaf 42686259806) (leaf 70927023349823)) (.fork (leaf 44535388905489) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 58203051) (leaf 135804653068499)) (.fork (leaf 1124119076801860423673539772486) (leaf 457201197817))) (.fork (.fork (leaf 4522423) (leaf 647)) (.fork (leaf 55528894341157) (leaf 4587981))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) false) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 69826975162455) (leaf 136905641205941)) (.fork (leaf 57662313) (leaf 40133852274697))) (.fork (.fork (leaf 4473267) (leaf 575)) (.fork (leaf 4530727) (leaf 1134023806189555049689116655690)))) (.fork (.fork (.fork (leaf 70926084202605) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219))) (.fork (.fork (leaf 99515801968661) (leaf 48051224604)) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119323) (.fork (leaf 1247920940039705221736103870584) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 58384725) (leaf 140204578660475)) (.fork (leaf 95115071037453) (leaf 4522451)))) (.fork (.fork (.fork (leaf 70926889607261) (leaf 61029808365639)) (.fork (leaf 50601672770) (leaf 99516339658901))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4972718)) (.fork (leaf 139103322218653) (leaf 911196409186092210184164016208))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4571549) (leaf 57105189)) (.fork (leaf 131403384741935) (leaf 66526426865689))) (.fork (.fork (leaf 141304358969569) (leaf 35737416622125)) (.fork (leaf 85218258542619) (leaf 68727060930605)))) (.fork (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (.fork (leaf 69823216672815) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 136905775308983))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [29, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(monoC true 19 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 58022805)) (.fork (leaf 4489725) (leaf 53823291506))) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 641)) (.fork (leaf 123709890896077) (leaf 69827109511271)))) (.fork (.fork (.fork (leaf 4588017) (leaf 88521223381137)) (.fork (leaf 57613155) (leaf 132503030833297))) (.fork (.fork (leaf 4432411) (leaf 4506093)) (.fork (leaf 120406926319643) (leaf 464449839883))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 107, 11] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 123709085556881) (leaf 137997098901619))) (.fork (.fork (leaf 4588027) (leaf 1158785629363652716749034520660)) (.fork (leaf 70927023825015) (leaf 4424133)))) (.fork (.fork (.fork (leaf 52212482138) (leaf 95117218521101)) (.fork (leaf 631) (leaf 121509793800269))) (.fork (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)) (.fork (leaf 4506031) (leaf 76425118900227))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533)) (.fork (leaf 931005867408065628105368862776) (leaf 4473335)))) (.fork (.fork (.fork (leaf 58399683) (leaf 96218744217647)) (.fork (leaf 140204578824383) (leaf 70926621089897))) (.fork (.fork (leaf 132506789388457) (leaf 458543538941)) (.fork (leaf 136901614297269) (leaf 655))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(incC true 18 37 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 112711552868493)) (.fork (leaf 53959077) (leaf 4211023))) (.fork (.fork (leaf 473577759523) (leaf 583)) (.fork (leaf 101716972740661) (leaf 1223161534422098876556561989742)))) (.fork (.fork (.fork (leaf 88521223397517) (leaf 56908557)) (.fork (leaf 4424129) (leaf 133605897822307))) (.fork (.fork (leaf 123709085196433) (leaf 55073325)) (.fork (leaf 4497955) (leaf 4424105))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58384761) (leaf 140204713140347)) (.fork (leaf 4555201) (leaf 4506001))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 138003407855771) (leaf 105015105871919)))) (.fork (.fork (.fork (leaf 4432411) (leaf 1163737994057491022556762914902)) (.fork (leaf 16079778123998781467) (leaf 458812007165))) (.fork (.fork (leaf 101716973658265) (leaf 665)) (.fork (leaf 35738356211759) (leaf 141302345244833))))) :=
  ⟨⟨⟨⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(incC true 18 37 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)) (.fork (leaf 31338296188937) (leaf 66527500755017))) (.fork (.fork (leaf 52883652708) (leaf 131407143526567)) (.fork (leaf 455456154355) (leaf 635)))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 123710025162959)) (.fork (leaf 121509793341517) (leaf 68727329169461))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)) (.fork (leaf 106114751783085) (leaf 69826572574767))))) :=
  ⟨⟨⟨⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 28] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16516663028425121947) (.fork (leaf 132507057627309) (leaf 86322065793051))) (.fork (.fork (leaf 56531679) (leaf 1104319288879598739917588643902)) (.fork (leaf 80814775779332) (leaf 792339658304644129070137081888)))) (.fork (.fork (.fork (leaf 4424161) (leaf 54532587)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 55401045) (leaf 4522421)) (.fork (leaf 615) (leaf 767577834835439090877182820374))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 8 [1, 2, 4] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)) (by decide +kernel)),(monoC true 10 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 434515632827)) (.fork (leaf 35736342732817) (leaf 114912724033613))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 132507192074449)) (.fork (leaf 141304358772929) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 99517413531813) (leaf 58186665))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(incC true 2 4 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 105015105904807) (leaf 141304358985975)) (.fork (leaf 54494462076) (leaf 136905372803303))) (.fork (.fork (leaf 4407703) (leaf 457066963705)) (.fork (leaf 645) (leaf 53778831)))) (.fork (.fork (.fork (leaf 4506061) (leaf 66528440279095)) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603))) (.fork (.fork (leaf 123705863938193) (leaf 57645927)) (.fork (leaf 68725718556749) (leaf 569))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1168690358493065901385463300184) (leaf 52229017165851)) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 106115691323553)) (.fork (leaf 129208120270947) (leaf 54876693)))) (.fork (.fork (.fork (leaf 137997233119347) (leaf 128104447402121)) (.fork (leaf 58384717) (leaf 140204578857083))) (.fork (.fork (leaf 124808194449539) (leaf 98416693764227)) (.fork (leaf 55253571) (leaf 40669405231))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100, 124, 76, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 88, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 35736342749201)) (.fork (leaf 911196408632676376074215096368) (leaf 4522397))) (.fork (.fork (leaf 57088803) (leaf 105015105675311)) (.fork (leaf 66526426865737) (leaf 123710025179351)))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 56171187)) (.fork (leaf 138001394393243) (leaf 45501833335))) (.fork (.fork (leaf 69823350956063) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(monoC true 19 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4440573)) (.fork (leaf 4587989) (leaf 69827243532351))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 639)) (.fork (leaf 35737953542169) (leaf 1138976170883411369896697167948)))) (.fork (.fork (.fork (leaf 4530727) (leaf 106114751766673)) (.fork (leaf 955748349207967563039883952259) (leaf 16480616639220310139))) (.fork (.fork (leaf 45631544647683) (leaf 46843117578)) (.fork (leaf 4588001) (leaf 448073278175))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412))) (.fork (.fork (leaf 51944013910) (leaf 454248047345)) (.fork (leaf 629) (leaf 436126442177)))) (.fork (.fork (.fork (leaf 4456879) (leaf 141304224555201)) (.fork (leaf 138004616012003) (leaf 461765157637))) (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 1188499817268446144018875940960) (leaf 985462536780692576485103419406))))) :=
  ⟨⟨⟨⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(incC true 15 31 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(incC true 3 7 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 58383297)) (.fork (leaf 105015105904687) (leaf 140204578889919))) (.fork (.fork (leaf 85214231765019) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313)))) (.fork (.fork (.fork (leaf 653) (leaf 67624193450011)) (.fork (leaf 4456927) (leaf 111610833232003))) (.fork (.fork (leaf 53942691) (leaf 134705544077493)) (.fork (leaf 103915996995637) (leaf 99513654485013))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 4571547) (leaf 56892171))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 129207851311203)) (.fork (leaf 55056939) (leaf 137996964552795)))) (.fork (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 58384743) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)) (.fork (leaf 95115071070253) (leaf 1153833264669796396540917596242))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 50 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 61029942616163)) (.fork (leaf 4555235) (leaf 4571537))) (.fork (.fork (leaf 452368769771) (leaf 103915996749877)) (.fork (leaf 599) (leaf 123709890928845)))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 4456943)) (.fork (leaf 4424093) (leaf 96218475782191))) (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 85218258313243)) (.fork (leaf 56138415) (leaf 671))))) :=
  ⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 14 28 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 123710025212065)) (.fork (leaf 4505997) (leaf 54122937))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 4473301)))) (.fork (.fork (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174)) (.fork (leaf 5218380) (leaf 53582199))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 4456945)) (.fork (leaf 470758843163) (leaf 106114751766697))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1267728283084220674327277207680) (leaf 89620063739907)) (.fork (leaf 16476099295160590435) (leaf 139104127393965))) (.fork (.fork (leaf 463241732871) (leaf 125909315919971)) (.fork (leaf 46440415236) (leaf 792339655980340863884071403552)))) (.fork (.fork (.fork (leaf 4522465) (leaf 54680061)) (.fork (leaf 58384669) (leaf 4407803))) (.fork (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)) (.fork (leaf 56630151028807) (leaf 4506085))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩,⟨(endC h 13 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55433817) (.fork (leaf 41877512257) (leaf 35736342700049))) (.fork (.fork (leaf 121510062301261) (leaf 57269049)) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 16512106102483017787)) (.fork (leaf 812149115899509319876720771140) (leaf 4506089))) (.fork (.fork (leaf 56351433) (leaf 5218911)) (.fork (leaf 54335955) (leaf 4506063))))) :=
  ⟨⟨⟨(monoC true 15 6 (by decide)),⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 61 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 96218744414255) (leaf 141304358985919))) (.fork (.fork (leaf 70927023808625) (leaf 4522391)) (.fork (leaf 55827081) (leaf 43488321625)))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 440690401997)) (.fork (leaf 136905641074869) (leaf 123705863905425))) (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 38655893521) (leaf 4538755))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 4489627)) (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718))) (.fork (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120)) (.fork (leaf 55024167) (leaf 137997233119291)))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 130307497681093) (leaf 452771472107)) (.fork (leaf 139103053717709) (leaf 4227441))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 14 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 98] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 467805692693) (leaf 141304358969537)) (.fork (leaf 62129722466349) (leaf 15935667331822084195))) (.fork (.fork (leaf 460288582399) (leaf 138001260044443)) (.fork (leaf 681) (leaf 123709890961617)))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 4235779))) (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 55777923)) (.fork (leaf 43085619283) (leaf 53746059))))) :=
  ⟨⟨⟨⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(incC true 19 38 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424141) (.fork (leaf 69827109511255) (leaf 138005152948451))) (.fork (.fork (leaf 4555265) (leaf 99513654485043)) (.fork (leaf 4440451) (leaf 102814740209691)))) (.fork (.fork (.fork (leaf 56711925) (leaf 46732801155093)) (.fork (leaf 47245819920) (leaf 133606032564323))) (.fork (.fork (leaf 132505178579089) (leaf 137997098901611)) (.fork (leaf 58384695) (leaf 1158778375661147563935220793428))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 22 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 70927023825007) (leaf 4440517)) (.fork (leaf 66528037642343) (leaf 53401953))) (.fork (.fork (leaf 66528306044981) (leaf 1228113899115955196763739390064)) (.fork (leaf 141303956119745) (leaf 80823165411331)))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 16512158879041675419)) (.fork (leaf 138004481728683) (leaf 56498907))) (.fork (.fork (leaf 140200551833775) (leaf 124802288148579)) (.fork (leaf 133) (leaf 1188499817268455153417690808416))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54483429) (leaf 114912858316945)) (.fork (leaf 931005867666333557036501631032) (leaf 4522487))) (.fork (.fork (leaf 478410187567) (leaf 140204578693311)) (.fork (leaf 70926889590897) (leaf 85216110813211)))) (.fork (.fork (.fork (leaf 4407751) (leaf 16084264681195659291)) (.fork (leaf 55990941) (leaf 106115288703145))) (.fork (.fork (leaf 44025258081) (leaf 35738221977645)) (.fork (leaf 112711552966797) (leaf 442032743119))))) :=
  ⟨⟨⟨⟨(monoC true 10 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 57826173)) (.fork (leaf 18143619719177) (leaf 39192829977))) (.fork (.fork (leaf 134702322065461) (leaf 4587993)) (.fork (leaf 91818415939715) (leaf 121506840682651)))) (.fork (.fork (.fork (leaf 4456897) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 451160662759))) (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 4456873) (leaf 58384765))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)) (by decide +kernel)),(carry (bothC h 11 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)) (.fork (leaf 97318524526737) (leaf 136904298930389))) (.fork (.fork (leaf 89619526868995) (leaf 62129856700463)) (.fork (leaf 16512158879041937563) (leaf 139104127590573)))) (.fork (.fork (.fork (leaf 102814874558491) (leaf 463107498759)) (.fork (leaf 792339658304644129070137147424) (leaf 4456929))) (.fork (.fork (leaf 4505999) (leaf 132506252353743)) (.fork (leaf 58384657) (leaf 138004481400955))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 125 109 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩,⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 886434585716887172541300916262)) (.fork (leaf 51272843340) (leaf 4440549))) (.fork (.fork (leaf 55417431) (leaf 4555189)) (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (leaf 57252663) (leaf 1064700371882249584611865968686)) (.fork (leaf 141304224751857) (leaf 120406925860891))) (.fork (.fork (leaf 16512123694669062235) (leaf 4456937)) (.fork (leaf 56335047) (leaf 5014111))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 25 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 54319569) (leaf 62127843418185)) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 96218744414351)) (.fork (leaf 141304358985967) (leaf 96210421866511)))) (.fork (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 4473271) (leaf 43354087511))) (.fork (.fork (leaf 440556167885) (leaf 4538829)) (.fork (leaf 139104933028021) (leaf 123708011454621))))) :=
  ⟨⟨⟨⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 472235418401) (leaf 4440499)) (.fork (leaf 51132995575837) (leaf 38521659407))) (.fork (.fork (leaf 99513654517813) (leaf 4505987)) (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759)))) (.fork (.fork (.fork (leaf 4407707) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 4243755))) (.fork (.fork (leaf 132506252353681) (leaf 137997233119339)) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719))))) :=
  ⟨⟨⟨⟨(incC true 27 55 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506027) (.fork (leaf 140204578791547) (leaf 124808731320451))) (.fork (.fork (leaf 65428391780451) (leaf 50467438656)) (.fork (leaf 128108474425541) (leaf 116008879808643)))) (.fork (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 4972590) (leaf 123709890863261))) (.fork (.fork (leaf 432904823479) (leaf 911196409186092210184164016176)) (.fork (leaf 4538781) (leaf 467671458581))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 1 2 2 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 131404458745903) (leaf 48933972287513)) (.fork (leaf 141304358969585) (leaf 136905775325399))) (.fork (.fork (leaf 62129722662957) (leaf 48933703852041)) (.fork (leaf 460154348287) (leaf 138001528610971)))) (.fork (.fork (.fork (leaf 679) (leaf 96216999387271)) (.fork (leaf 54155709) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 62127843434569) (leaf 4571565)) (.fork (leaf 4465183) (leaf 66527500738633))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 132504104607917)))) (.fork (.fork (.fork (leaf 4407683) (leaf 16476112489837125755)) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (.fork (leaf 29139004497941) (leaf 4456895)) (.fork (leaf 127008962797667) (leaf 54712833))))) :=
  ⟨⟨⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 132506252353741) (leaf 137997233135739)) (.fork (leaf 4555259) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 42280214599) (leaf 92919001391241)) (.fork (leaf 53385567) (leaf 141303956250849)))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 138004750229731)) (.fork (leaf 1188499817268455151218130681952) (leaf 123709085573325))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 4456951)) (.fork (leaf 478275953455) (leaf 48934106603545))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 70927023743041)) (.fork (leaf 85214097530899) (leaf 55974555))) (.fork (.fork (leaf 43891023967) (leaf 95118293082253)) (.fork (leaf 441898509007) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (leaf 57809787) (leaf 39058595863)) (.fork (leaf 78624276406403) (leaf 140203773255855))) (.fork (.fork (leaf 88521223397525) (leaf 1109252612881106658073752371264)) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,⟨(incC true 7 14 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 451026428647)) (.fork (leaf 137996964552763) (leaf 4473337))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)) (.fork (leaf 4407723) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 124807791796355)) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 134702859460661) (leaf 139103322218709))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel)),(incC true 13 26 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 52642485) (leaf 35736342749209)) (.fork (leaf 911196409186092210183895384112) (leaf 4440477))) (.fork (.fork (leaf 57072417) (leaf 131403384938543)) (.fork (leaf 85216110796819) (leaf 56154801)))) (.fork (.fork (.fork (leaf 45099130993) (leaf 35738356146207)) (.fork (leaf 62127843434573) (leaf 140204444672215))) (.fork (.fork (leaf 57990033) (leaf 4489645)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))))) :=
  ⟨⟨⟨⟨(incC true 0 1 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 29, 77] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 53286355050)) (.fork (leaf 118209782145159) (leaf 55630449))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 5218508)) (.fork (leaf 66524279136309) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)) (.fork (leaf 97318390276241) (leaf 67626072694811))) (.fork (.fork (leaf 107212249784323) (leaf 1218209169838954549289179250796)) (.fork (leaf 127008827564131) (leaf 46574649350))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538849) (.fork (leaf 447939044063) (leaf 4440571))) (.fork (.fork (leaf 4538773) (leaf 454113813233)) (.fork (leaf 625) (leaf 767577834835439091427274276902)))) (.fork (.fork (.fork (leaf 53221707) (leaf 130306155323469)) (.fork (leaf 822053844696854088489839919116) (leaf 141304224686305))) (.fork (.fork (leaf 62126769446957) (leaf 461630923525)) (.fork (leaf 673482905652448238364382052364) (leaf 4260159))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel)),⟨(incC true 11 22 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 9 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 3 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4538831)) (.fork (leaf 1242968575382764907675556167798) (leaf 127005338443943))) (.fork (.fork (leaf 58219437) (leaf 105015105904783)) (.fork (leaf 140204578889967) (leaf 457335431929)))) (.fork (.fork (.fork (leaf 4571575) (leaf 649)) (.fork (leaf 85221748859011) (leaf 139104664461493))) (.fork (.fork (leaf 123708011454617) (leaf 577)) (.fork (leaf 141303956119769) (leaf 4563499))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [108, 112, 124, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 34636696870927) (leaf 4407755)) (.fork (leaf 4522395) (leaf 56875785))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 138005018534011) (leaf 97318389293101))) (.fork (.fork (leaf 65427854876743) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 121510330736797))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 53025075) (leaf 35736342732825)) (.fork (leaf 141304358904033) (leaf 62125695688749))) (.fork (.fork (leaf 4473303) (leaf 86322064891931)) (.fork (leaf 1208304440598833875863278780520) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 46173003905) (leaf 443777786579)) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 4555261) (leaf 135804250415303)) (.fork (leaf 66528037642313) (leaf 643))))) :=
  ⟨⟨⟨⟨(monoC true 2 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 63 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 66524279119897) (leaf 53762445)) (.fork (leaf 4440525) (leaf 69827109511223))) (.fork (.fork (leaf 138005287166179) (leaf 123705863938201)) (.fork (leaf 57629541) (leaf 99509896421429)))) (.fork (.fork (.fork (leaf 4465183) (leaf 18144022454287)) (.fork (leaf 140203907735783) (leaf 120406926254107))) (.fork (.fork (leaf 464584073995) (leaf 125909316690019)) (.fork (leaf 88520417976457) (leaf 54843921))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)) (.fork (leaf 58384705) (leaf 141304224768237))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991)) (.fork (leaf 4473285) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 112713163448397) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))) (.fork (.fork (leaf 141303419248833) (leaf 99517815234611)) (.fork (leaf 89619258433539) (leaf 51129505521691))))) :=
  ⟨⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 132507057823917)) (.fork (leaf 56515293) (leaf 1105924))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 4407695)) (.fork (leaf 54499815) (leaf 931005867666333557036501762104)))) (.fork (.fork (.fork (leaf 7129) (leaf 105015105872015)) (.fork (leaf 1262776220732490710621275799678) (leaf 16079760531812474907))) (.fork (.fork (leaf 136904835899561) (leaf 458677773053)) (.fork (leaf 657) (leaf 33538661785629))))) :=
  ⟨⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (orientC (d:=d) (t:=t) ori 2 [1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 29 13 77 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(incC true 18 37 7 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [47] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (leaf 4587999) (leaf 980510172086854270676569718796)) (.fork (leaf 53975463) (leaf 473711993635))) (.fork (.fork (leaf 585) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 1223157303181730225354450518126)))) (.fork (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257))))) :=
  ⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 5 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [11] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4522433))) (.fork (.fork (leaf 4440547) (leaf 4489617)) (.fork (leaf 101716973625397) (leaf 39729766433)))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 131404458746023)) (.fork (leaf 66526426882121) (leaf 4407807))) (.fork (.fork (leaf 70926889590849) (leaf 85214231748627)) (.fork (leaf 16084282273381965851) (leaf 56007327))))) (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 44562194537)) (.fork (leaf 68723570810925) (leaf 442166977231))) (.fork (.fork (leaf 56628540203047) (leaf 57842559)) (.fork (leaf 130303738880045) (leaf 123709890961621)))) (.fork (.fork (.fork (leaf 70927023824959) (leaf 4506053)) (.fork (leaf 55597677) (leaf 42548682827))) (.fork (.fork (leaf 53418339) (leaf 130306960629837)) (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761)))))) (.fork (.fork (.fork (.fork (.fork (leaf 107211444477955) (leaf 139104396091565)) (.fork (leaf 86322065858587) (leaf 9328181252))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 1188499817268455153417691201632)) (.fork (leaf 4456847) (leaf 54516201)))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 138005018271867)) (.fork (leaf 130303738617901) (leaf 121510599237829))) (.fork (.fork (leaf 125908377247941) (leaf 51004375112)) (.fork (leaf 1198399711211152762293703704676) (leaf 1000319630567095617528907464724))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 41206341687)) (.fork (leaf 141304358904001) (leaf 4522455))) (.fork (.fork (leaf 59930162339885) (leaf 56318661)) (.fork (leaf 103915996946589) (leaf 689)))) (.fork (.fork (.fork (leaf 787387293610796814962434359326) (leaf 113811198713999)) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 4588029) (leaf 96211495673895)) (.fork (leaf 54225993848) (leaf 135804115935383))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55794309) (.fork (leaf 4407735) (leaf 43219853397))) (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 440421933773)) (.fork (leaf 4489677) (leaf 66528440279127)))) (.fork (.fork (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)) (.fork (leaf 38118957065) (leaf 99509627953189))) (.fork (.fork (leaf 4473219) (leaf 34636831121435)) (.fork (leaf 120409073868827) (leaf 56728311))))) (.fork (.fork (.fork (.fork (leaf 46732801187861) (leaf 125909316427875)) (.fork (leaf 114908697043081) (leaf 54860307))) (.fork (.fork (leaf 95119231787051) (leaf 137997098901563)) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)))) (.fork (.fork (.fork (leaf 4440491) (leaf 139105066770555)) (.fork (leaf 124807926014083) (leaf 130307766132963))) (.fork (.fork (leaf 85222285795459) (leaf 452503003883)) (.fork (leaf 99516876496949) (leaf 123709890928797)))))) (.fork (.fork (.fork (.fork (.fork (leaf 53328528793625) (leaf 911196409186092210184163819568)) (.fork (leaf 4506095) (leaf 467537224469))) (.fork (.fork (leaf 70926621089857) (leaf 85218258280467)) (.fork (leaf 48933166948361) (leaf 460020114175)))) (.fork (.fork (.fork (leaf 673) (leaf 69823350956079)) (.fork (leaf 54139323) (leaf 1143928535577249675705230409806))) (.fork (.fork (leaf 140204444672183) (leaf 4506029)) (.fork (leaf 4424189) (leaf 4538837))))) (.fork (.fork (.fork (.fork (leaf 455724622579) (leaf 42817151055)) (.fork (leaf 53598585) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 4506097) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275)))) (.fork (.fork (.fork (leaf 99509627953203) (leaf 107213323526147)) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 4489723)) (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630687899719) (.fork (leaf 4588005) (leaf 55450203))) (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 114912723574861) (leaf 822053845287203943693542834244)))) (.fork (.fork (.fork (leaf 132507057856721) (leaf 57285435)) (.fork (leaf 4407727) (leaf 141304224686273))) (.fork (.fork (leaf 62125695672337) (leaf 56367819)) (.fork (leaf 124801751244899) (leaf 54352341))))) (.fork (.fork (.fork (.fork (leaf 4587983) (leaf 62127843418129)) (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333))) (.fork (.fork (leaf 131404458746027) (leaf 140204578889951)) (.fork (leaf 96214717030447) (leaf 70927023808577)))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 43756789853)) (.fork (leaf 4407775) (leaf 94018647187587))) (.fork (.fork (leaf 139104664330421) (leaf 123708011454609)) (.fork (leaf 4571523) (leaf 4538779)))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946)) (.fork (leaf 55530505183301) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)) (.fork (leaf 137996964618299) (leaf 4424185)))) (.fork (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 58384741)) (.fork (leaf 4571561) (leaf 841863304062557166928214507540))) (.fork (.fork (leaf 139105067229307) (leaf 4571585)) (.fork (leaf 49796268086) (leaf 4506083))))) (.fork (.fork (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 134702591025205) (leaf 40132468775))) (.fork (.fork (leaf 138003407790235) (leaf 112706183635021)) (.fork (leaf 1020129090227928585098253926428) (leaf 70926889525313)))) (.fork (.fork (.fork (leaf 85216110829595) (leaf 136905372803241)) (.fork (leaf 136901614280873) (leaf 44964896879))) (.fork (.fork (leaf 44535523156041) (leaf 4424109)) (.fork (leaf 4440533) (leaf 48930482233353))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4587973) (leaf 55614063)) (.fork (leaf 42682916941) (leaf 140202833862871))) (.fork (.fork (leaf 53565813) (leaf 4424177)) (.fork (leaf 57465681) (leaf 132503030849709)))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 123709622493337)) (.fork (leaf 107211712913411) (leaf 703197093815532109814848192524))) (.fork (.fork (leaf 16480603444543774819) (leaf 130307497500845)) (.fork (leaf 120407060602907) (leaf 56548065))))) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 4489697)) (.fork (leaf 54663675) (leaf 123709085573265))) (.fork (.fork (leaf 130303739125805) (leaf 1252872095844639916863203786938)) (.fork (leaf 51407077454) (leaf 4473317)))) (.fork (.fork (.fork (leaf 4473237) (leaf 453979579121)) (.fork (leaf 42334217707533) (leaf 623))) (.fork (.fork (leaf 92918464454791) (leaf 53205321)) (.fork (leaf 1064685864255900868649226977326) (leaf 141304224751841)))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 16516610251866202171)) (.fork (leaf 461496689413) (leaf 106115691372719))) (.fork (.fork (leaf 42686259806) (leaf 70927023349823)) (.fork (leaf 44535388905489) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 58203051) (leaf 135804653068499)) (.fork (leaf 1124119076801860423673539772486) (leaf 457201197817))) (.fork (.fork (leaf 4522423) (leaf 647)) (.fork (leaf 55528894341157) (leaf 4587981))))) (.fork (.fork (.fork (.fork (leaf 69826975162455) (leaf 136905641205941)) (.fork (leaf 57662313) (leaf 40133852274697))) (.fork (.fork (leaf 4473267) (leaf 575)) (.fork (leaf 4530727) (leaf 1134023806189555049689116655690)))) (.fork (.fork (.fork (leaf 70926084202605) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219))) (.fork (.fork (leaf 99515801968661) (leaf 48051224604)) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119323) (.fork (leaf 1247920940039705221736103870584) (leaf 1049843277800734667185862017064))) (.fork (.fork (leaf 58384725) (leaf 140204578660475)) (.fork (leaf 95115071037453) (leaf 4522451)))) (.fork (.fork (.fork (leaf 70926889607261) (leaf 61029808365639)) (.fork (leaf 50601672770) (leaf 99516339658901))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 4972718)) (.fork (leaf 139103322218653) (leaf 911196409186092210184164016208))))) (.fork (.fork (.fork (.fork (leaf 4571549) (leaf 57105189)) (.fork (leaf 131403384741935) (leaf 66526426865689))) (.fork (.fork (leaf 141304358969569) (leaf 35737416622125)) (.fork (leaf 85218258542619) (leaf 68727060930605)))) (.fork (.fork (.fork (leaf 15940171481205268579) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 45636067449))) (.fork (.fork (leaf 69823216672815) (leaf 443643552467)) (.fork (leaf 1143928535577249675705230868558) (leaf 136905775308983)))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 58022805)) (.fork (leaf 4489725) (leaf 53823291506))) (.fork (.fork (leaf 1005271995260933923337441165334) (leaf 641)) (.fork (leaf 123709890896077) (leaf 69827109511271)))) (.fork (.fork (.fork (leaf 4588017) (leaf 88521223381137)) (.fork (leaf 57613155) (leaf 132503030833297))) (.fork (.fork (leaf 4432411) (leaf 4506093)) (.fork (leaf 120406926319643) (leaf 464449839883))))) (.fork (.fork (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 123709085556881) (leaf 137997098901619))) (.fork (.fork (leaf 4588027) (leaf 1158785629363652716749034520660)) (.fork (leaf 70927023825015) (leaf 4424133)))) (.fork (.fork (.fork (leaf 52212482138) (leaf 95117218521101)) (.fork (leaf 631) (leaf 121509793800269))) (.fork (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)) (.fork (leaf 4506031) (leaf 76425118900227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 16516663028424859803) (leaf 138004481728715))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 132505178595533)) (.fork (leaf 931005867408065628105368862776) (leaf 4473335)))) (.fork (.fork (.fork (leaf 58399683) (leaf 96218744217647)) (.fork (leaf 140204578824383) (leaf 70926621089897))) (.fork (.fork (leaf 132506789388457) (leaf 458543538941)) (.fork (leaf 136901614297269) (leaf 655))))) (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 112711552868493)) (.fork (leaf 53959077) (leaf 4211023))) (.fork (.fork (leaf 473577759523) (leaf 583)) (.fork (leaf 101716972740661) (leaf 1223161534422098876556561989742)))) (.fork (.fork (.fork (leaf 88521223397517) (leaf 56908557)) (.fork (leaf 4424129) (leaf 133605897822307))) (.fork (.fork (leaf 123709085196433) (leaf 55073325)) (.fork (leaf 4497955) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384761) (leaf 140204713140347)) (.fork (leaf 4555201) (leaf 4506001))) (.fork (.fork (leaf 101716973494325) (leaf 593)) (.fork (leaf 138003407855771) (leaf 105015105871919)))) (.fork (.fork (.fork (leaf 4432411) (leaf 1163737994057491022556762914902)) (.fork (leaf 16079778123998781467) (leaf 458812007165))) (.fork (.fork (leaf 101716973658265) (leaf 665)) (.fork (leaf 35738356211759) (leaf 141302345244833))))) (.fork (.fork (.fork (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)) (.fork (leaf 31338296188937) (leaf 66527500755017))) (.fork (.fork (leaf 52883652708) (leaf 131407143526567)) (.fork (leaf 455456154355) (leaf 635)))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 123710025162959)) (.fork (leaf 121509793341517) (leaf 68727329169461))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)) (.fork (leaf 106114751783085) (leaf 69826572574767)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16516663028425121947) (.fork (leaf 132507057627309) (leaf 86322065793051))) (.fork (.fork (leaf 56531679) (leaf 1104319288879598739917588643902)) (.fork (leaf 80814775779332) (leaf 792339658304644129070137081888)))) (.fork (.fork (.fork (leaf 4424161) (leaf 54532587)) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 55401045) (leaf 4522421)) (.fork (leaf 615) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 434515632827)) (.fork (leaf 35736342732817) (leaf 114912724033613))) (.fork (.fork (leaf 822053845287203943693542785036) (leaf 132507192074449)) (.fork (leaf 141304358772929) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 99517413531813) (leaf 58186665)))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015105904807) (leaf 141304358985975)) (.fork (leaf 54494462076) (leaf 136905372803303))) (.fork (.fork (leaf 4407703) (leaf 457066963705)) (.fork (leaf 645) (leaf 53778831)))) (.fork (.fork (.fork (leaf 4506061) (leaf 66528440279095)) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603))) (.fork (.fork (leaf 123705863938193) (leaf 57645927)) (.fork (leaf 68725718556749) (leaf 569))))) (.fork (.fork (.fork (.fork (leaf 1168690358493065901385463300184) (leaf 52229017165851)) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 106115691323553)) (.fork (leaf 129208120270947) (leaf 54876693)))) (.fork (.fork (.fork (leaf 137997233119347) (leaf 128104447402121)) (.fork (leaf 58384717) (leaf 140204578857083))) (.fork (.fork (leaf 124808194449539) (leaf 98416693764227)) (.fork (leaf 55253571) (leaf 40669405231))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 35736342749201)) (.fork (leaf 911196408632676376074215096368) (leaf 4522397))) (.fork (.fork (leaf 57088803) (leaf 105015105675311)) (.fork (leaf 66526426865737) (leaf 123710025179351)))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 56171187)) (.fork (leaf 138001394393243) (leaf 45501833335))) (.fork (.fork (leaf 69823350956063) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 58006419))))) (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4440573)) (.fork (leaf 4587989) (leaf 69827243532351))) (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 639)) (.fork (leaf 35737953542169) (leaf 1138976170883411369896697167948)))) (.fork (.fork (.fork (leaf 4530727) (leaf 106114751766673)) (.fork (leaf 955748349207967563039883952259) (leaf 16480616639220310139))) (.fork (.fork (leaf 45631544647683) (leaf 46843117578)) (.fork (leaf 4588001) (leaf 448073278175)))))) (.fork (.fork (.fork (.fork (.fork (leaf 58384685) (leaf 130304007577645)) (.fork (leaf 4522491) (leaf 1158785629363639204299945443412))) (.fork (.fork (leaf 51944013910) (leaf 454248047345)) (.fork (leaf 629) (leaf 436126442177)))) (.fork (.fork (.fork (leaf 4456879) (leaf 141304224555201)) (.fork (leaf 138004616012003) (leaf 461765157637))) (.fork (.fork (leaf 140200686117039) (leaf 124802288115811)) (.fork (leaf 1188499817268446144018875940960) (leaf 985462536780692576485103419406))))) (.fork (.fork (.fork (.fork (leaf 931005867666333555936184696888) (leaf 58383297)) (.fork (leaf 105015105904687) (leaf 140204578889919))) (.fork (.fork (leaf 85214231765019) (leaf 136905372803301)) (.fork (leaf 55958169) (leaf 101717107974313)))) (.fork (.fork (.fork (leaf 653) (leaf 67624193450011)) (.fork (leaf 4456927) (leaf 111610833232003))) (.fork (.fork (leaf 53942691) (leaf 134705544077493)) (.fork (leaf 103915996995637) (leaf 99513654485013)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 4571547) (leaf 56892171))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 129207851311203)) (.fork (leaf 55056939) (leaf 137996964552795)))) (.fork (.fork (.fork (leaf 4456953) (leaf 1049843277800734667185996464168)) (.fork (leaf 58384743) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)) (.fork (leaf 95115071070253) (leaf 1153833264669796396540917596242))))) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 61029942616163)) (.fork (leaf 4555235) (leaf 4571537))) (.fork (.fork (leaf 452368769771) (leaf 103915996749877)) (.fork (leaf 599) (leaf 123709890928845)))) (.fork (.fork (.fork (leaf 911196409186092209084383756336) (leaf 4456943)) (.fork (leaf 4424093) (leaf 96218475782191))) (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 85218258313243)) (.fork (leaf 56138415) (leaf 671)))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 123710025212065)) (.fork (leaf 4505997) (leaf 54122937))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 4473301)))) (.fork (.fork (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174)) (.fork (leaf 5218380) (leaf 53582199))) (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 4456945)) (.fork (leaf 470758843163) (leaf 106114751766697))))) (.fork (.fork (.fork (.fork (leaf 1267728283084220674327277207680) (leaf 89620063739907)) (.fork (leaf 16476099295160590435) (leaf 139104127393965))) (.fork (.fork (leaf 463241732871) (leaf 125909315919971)) (.fork (leaf 46440415236) (leaf 792339655980340863884071403552)))) (.fork (.fork (.fork (leaf 4522465) (leaf 54680061)) (.fork (leaf 58384669) (leaf 4407803))) (.fork (.fork (leaf 4268551) (leaf 1119161876109595754168954421316)) (.fork (leaf 56630151028807) (leaf 4506085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55433817) (.fork (leaf 41877512257) (leaf 35736342700049))) (.fork (.fork (leaf 121510062301261) (leaf 57269049)) (.fork (leaf 1064700371882249584611865968782) (leaf 141304224751809)))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 16512106102483017787)) (.fork (leaf 812149115899509319876720771140) (leaf 4506089))) (.fork (.fork (leaf 56351433) (leaf 5218911)) (.fork (leaf 54335955) (leaf 4506063))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 96218744414255) (leaf 141304358985919))) (.fork (.fork (leaf 70927023808625) (leaf 4522391)) (.fork (leaf 55827081) (leaf 43488321625)))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 440690401997)) (.fork (leaf 136905641074869) (leaf 123705863905425))) (.fork (.fork (leaf 472369652513) (leaf 68725718491165)) (.fork (leaf 38655893521) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 4489627)) (.fork (leaf 1109271653573446052925511303232) (leaf 48185458718))) (.fork (.fork (leaf 127008828055651) (leaf 990414902064898750246649135120)) (.fork (leaf 55024167) (leaf 137997233119291)))) (.fork (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 130307497681093) (leaf 452771472107)) (.fork (leaf 139103053717709) (leaf 4227441))))) (.fork (.fork (.fork (.fork (leaf 467805692693) (leaf 141304358969537)) (.fork (leaf 62129722466349) (leaf 15935667331822084195))) (.fork (.fork (leaf 460288582399) (leaf 138001260044443)) (.fork (leaf 681) (leaf 123709890961617)))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 475322802985)) (.fork (leaf 4522493) (leaf 4235779))) (.fork (.fork (leaf 1005262323854377006304043515926) (leaf 55777923)) (.fork (leaf 43085619283) (leaf 53746059)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (.fork (leaf 69827109511255) (leaf 138005152948451))) (.fork (.fork (leaf 4555265) (leaf 99513654485043)) (.fork (leaf 4440451) (leaf 102814740209691)))) (.fork (.fork (.fork (leaf 56711925) (leaf 46732801155093)) (.fork (leaf 47245819920) (leaf 133606032564323))) (.fork (.fork (leaf 132505178579089) (leaf 137997098901611)) (.fork (leaf 58384695) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (.fork (leaf 70927023825007) (leaf 4440517)) (.fork (leaf 66528037642343) (leaf 53401953))) (.fork (.fork (leaf 66528306044981) (leaf 1228113899115955196763739390064)) (.fork (leaf 141303956119745) (leaf 80823165411331)))) (.fork (.fork (.fork (leaf 62129856897103) (leaf 16512158879041675419)) (.fork (leaf 138004481728683) (leaf 56498907))) (.fork (.fork (leaf 140200551833775) (leaf 124802288148579)) (.fork (leaf 133) (leaf 1188499817268455153417690808416)))))) (.fork (.fork (.fork (.fork (.fork (leaf 54483429) (leaf 114912858316945)) (.fork (leaf 931005867666333557036501631032) (leaf 4522487))) (.fork (.fork (leaf 478410187567) (leaf 140204578693311)) (.fork (leaf 70926889590897) (leaf 85216110813211)))) (.fork (.fork (.fork (leaf 4407751) (leaf 16084264681195659291)) (.fork (leaf 55990941) (leaf 106115288703145))) (.fork (.fork (leaf 44025258081) (leaf 35738221977645)) (.fork (leaf 112711552966797) (leaf 442032743119))))) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 57826173)) (.fork (leaf 18143619719177) (leaf 39192829977))) (.fork (.fork (leaf 134702322065461) (leaf 4587993)) (.fork (leaf 91818415939715) (leaf 121506840682651)))) (.fork (.fork (.fork (leaf 4456897) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 451160662759))) (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 4456873) (leaf 58384765))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)) (.fork (leaf 97318524526737) (leaf 136904298930389))) (.fork (.fork (leaf 89619526868995) (leaf 62129856700463)) (.fork (leaf 16512158879041937563) (leaf 139104127590573)))) (.fork (.fork (.fork (leaf 102814874558491) (leaf 463107498759)) (.fork (leaf 792339658304644129070137147424) (leaf 4456929))) (.fork (.fork (leaf 4505999) (leaf 132506252353743)) (.fork (leaf 58384657) (leaf 138004481400955))))) (.fork (.fork (.fork (.fork (leaf 1119166712108022117865006071876) (leaf 886434585716887172541300916262)) (.fork (leaf 51272843340) (leaf 4440549))) (.fork (.fork (leaf 55417431) (leaf 4555189)) (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (leaf 57252663) (leaf 1064700371882249584611865968686)) (.fork (leaf 141304224751857) (leaf 120406925860891))) (.fork (.fork (leaf 16512123694669062235) (leaf 4456937)) (.fork (leaf 56335047) (leaf 5014111)))))) (.fork (.fork (.fork (.fork (.fork (leaf 54319569) (leaf 62127843418185)) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 96218744414351)) (.fork (leaf 141304358985967) (leaf 96210421866511)))) (.fork (.fork (.fork (leaf 54628696190) (leaf 55810695)) (.fork (leaf 4473271) (leaf 43354087511))) (.fork (.fork (leaf 440556167885) (leaf 4538829)) (.fork (leaf 139104933028021) (leaf 123708011454621))))) (.fork (.fork (.fork (.fork (leaf 472235418401) (leaf 4440499)) (.fork (leaf 51132995575837) (leaf 38521659407))) (.fork (.fork (leaf 99513654517813) (leaf 4505987)) (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759)))) (.fork (.fork (.fork (leaf 4407707) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 4243755))) (.fork (.fork (leaf 132506252353681) (leaf 137997233119339)) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506027) (.fork (leaf 140204578791547) (leaf 124808731320451))) (.fork (.fork (leaf 65428391780451) (leaf 50467438656)) (.fork (leaf 128108474425541) (leaf 116008879808643)))) (.fork (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 4972590) (leaf 123709890863261))) (.fork (.fork (leaf 432904823479) (leaf 911196409186092210184164016176)) (.fork (leaf 4538781) (leaf 467671458581))))) (.fork (.fork (.fork (.fork (leaf 131404458745903) (leaf 48933972287513)) (.fork (leaf 141304358969585) (leaf 136905775325399))) (.fork (.fork (leaf 62129722662957) (leaf 48933703852041)) (.fork (leaf 460154348287) (leaf 138001528610971)))) (.fork (.fork (.fork (leaf 679) (leaf 96216999387271)) (.fork (leaf 54155709) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 62127843434569) (leaf 4571565)) (.fork (leaf 4465183) (leaf 66527500738633)))))) (.fork (.fork (.fork (.fork (.fork (leaf 53689057392) (leaf 455858856691)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169))) (.fork (.fork (leaf 66524816023605) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 132504104607917)))) (.fork (.fork (.fork (leaf 4407683) (leaf 16476112489837125755)) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (.fork (leaf 29139004497941) (leaf 4456895)) (.fork (leaf 127008962797667) (leaf 54712833))))) (.fork (.fork (.fork (.fork (leaf 132506252353741) (leaf 137997233135739)) (.fork (leaf 4555259) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 42280214599) (leaf 92919001391241)) (.fork (leaf 53385567) (leaf 141303956250849)))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 138004750229731)) (.fork (leaf 1188499817268455151218130681952) (leaf 123709085573325))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 4456951)) (.fork (leaf 478275953455) (leaf 48934106603545))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578824415) (leaf 70927023743041)) (.fork (leaf 85214097530899) (leaf 55974555))) (.fork (.fork (leaf 43891023967) (leaf 95118293082253)) (.fork (leaf 441898509007) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (leaf 57809787) (leaf 39058595863)) (.fork (leaf 78624276406403) (leaf 140203773255855))) (.fork (.fork (leaf 88521223397525) (leaf 1109252612881106658073752371264)) (.fork (leaf 881482221023039860632889884708) (leaf 133605898084451))))) (.fork (.fork (.fork (.fork (leaf 990405230067978467210733617168) (leaf 451026428647)) (.fork (leaf 137996964552763) (leaf 4473337))) (.fork (.fork (leaf 1049828770395719859609753681960) (leaf 58384753)) (.fork (leaf 4407723) (leaf 841863304062557166928214507588)))) (.fork (.fork (.fork (leaf 139105067032699) (leaf 124807791796355)) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 134702859460661) (leaf 139103322218709)))))) (.fork (.fork (.fork (.fork (.fork (leaf 52642485) (leaf 35736342749209)) (.fork (leaf 911196409186092210183895384112) (leaf 4440477))) (.fork (.fork (leaf 57072417) (leaf 131403384938543)) (.fork (leaf 85216110796819) (leaf 56154801)))) (.fork (.fork (.fork (leaf 45099130993) (leaf 35738356146207)) (.fork (leaf 62127843434573) (leaf 140204444672215))) (.fork (.fork (leaf 57990033) (leaf 4489645)) (.fork (leaf 1257824460501553204927940493436) (leaf 4522453))))) (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 53286355050)) (.fork (leaf 118209782145159) (leaf 55630449))) (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 5218508)) (.fork (leaf 66524279136309) (leaf 140202833862863)))) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)) (.fork (leaf 97318390276241) (leaf 67626072694811))) (.fork (.fork (leaf 107212249784323) (leaf 1218209169838954549289179250796)) (.fork (leaf 127008827564131) (leaf 46574649350)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538849) (.fork (leaf 447939044063) (leaf 4440571))) (.fork (.fork (leaf 4538773) (leaf 454113813233)) (.fork (leaf 625) (leaf 767577834835439091427274276902)))) (.fork (.fork (.fork (leaf 53221707) (leaf 130306155323469)) (.fork (leaf 822053844696854088489839919116) (leaf 141304224686305))) (.fork (.fork (leaf 62126769446957) (leaf 461630923525)) (.fork (leaf 673482905652448238364382052364) (leaf 4260159))))) (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 4538831)) (.fork (leaf 1242968575382764907675556167798) (leaf 127005338443943))) (.fork (.fork (leaf 58219437) (leaf 105015105904783)) (.fork (leaf 140204578889967) (leaf 457335431929)))) (.fork (.fork (.fork (leaf 4571575) (leaf 649)) (.fork (leaf 85221748859011) (leaf 139104664461493))) (.fork (.fork (leaf 123708011454617) (leaf 577)) (.fork (leaf 141303956119769) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870927) (leaf 4407755)) (.fork (leaf 4522395) (leaf 56875785))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093)) (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)))) (.fork (.fork (.fork (leaf 55040553) (leaf 137996964618331)) (.fork (leaf 138005018534011) (leaf 97318389293101))) (.fork (.fork (leaf 65427854876743) (leaf 117110136348821)) (.fork (leaf 4440501) (leaf 121510330736797))))) (.fork (.fork (.fork (.fork (leaf 53025075) (leaf 35736342732825)) (.fork (leaf 141304358904033) (leaf 62125695688749))) (.fork (.fork (leaf 4473303) (leaf 86322064891931)) (.fork (leaf 1208304440598833875863278780520) (leaf 106115557138605)))) (.fork (.fork (.fork (leaf 46173003905) (leaf 443777786579)) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 4555261) (leaf 135804250415303)) (.fork (leaf 66528037642313) (leaf 643))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524279119897) (leaf 53762445)) (.fork (leaf 4440525) (leaf 69827109511223))) (.fork (.fork (leaf 138005287166179) (leaf 123705863938201)) (.fork (leaf 57629541) (leaf 99509896421429)))) (.fork (.fork (.fork (leaf 4465183) (leaf 18144022454287)) (.fork (leaf 140203907735783) (leaf 120406926254107))) (.fork (.fork (leaf 464584073995) (leaf 125909316690019)) (.fork (leaf 88520417976457) (leaf 54843921))))) (.fork (.fork (.fork (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)) (.fork (leaf 58384705) (leaf 141304224768237))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 70927023824991)) (.fork (leaf 4473285) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 112713163448397) (leaf 66528305913909)) (.fork (leaf 1228113899115955198962762645616) (leaf 57432909))) (.fork (.fork (leaf 141303419248833) (leaf 99517815234611)) (.fork (leaf 89619258433539) (leaf 51129505521691)))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856897071) (leaf 132507057823917)) (.fork (leaf 56515293) (leaf 1105924))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 4407695)) (.fork (leaf 54499815) (leaf 931005867666333557036501762104)))) (.fork (.fork (.fork (leaf 7129) (leaf 105015105872015)) (.fork (leaf 1262776220732490710621275799678) (leaf 16079760531812474907))) (.fork (.fork (leaf 136904835899561) (leaf 458677773053)) (.fork (leaf 657) (leaf 33538661785629))))) (.fork (.fork (.fork (.fork (leaf 4587999) (leaf 980510172086854270676569718796)) (.fork (leaf 53975463) (leaf 473711993635))) (.fork (.fork (leaf 585) (leaf 138003542139035)) (.fork (leaf 109410601984131) (leaf 1223157303181730225354450518126)))) (.fork (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4555257) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [185757470720,984185451792022408108281879,120139825651606370488345,14183886583664694,3961659608259595000986059673671,127596536630518583374,116292382422731106390095,8451416384296620163979120722,8451416384296690532723298388,559878120757257931113495510918467700,122368679916897112200,8151540208433283004430651529,3822993396831870252159535779978,4001278522268382470115626193036,4476666848432088471460022194317,4476647504438383016675815592078,36775956623,38386765968,38923702417,40534511762,41071448211,43219194004,44830003349,49125494934,51273240727,51810177176,52884050073,53420986522,54494859419,55568732316,56105668765,56642605214,57179541663,57716478112,58253414561,59327287458,59864223907,60401160356,62548906149,64159715494,64696651943,66307461288,66844397737,68992143530,170744811691,118212059720505757868,118608380885760872621,1901354979503,1907260625072,127989809984170758322,15624128417435837,15575371702440126,1038482444534174224814273,8451416384314775299976958173,303476245283290184458277090,1761687081188,293746477541051749406670909783456389397697630444,146848911597,120541450478,1439801270833192475938840372119165069064391943890276599,146312696056,170726461689,305741993610885359085577106872766697722,150605435131,148996395262,145238757631,93546141322454630607524528180994954336668687929603,133428187397,146312433926,86238722273439383881367815941645631050595296612623,147384996112,37322139533397152902651340084777236,162678575381,54766539030,281811264703101614960239757234191733015,7962944238798538692620816667,955396255074551249113372,129132171550,133426352415,114098213152,118260847290719539491,121467608145554379049,281815159004974887521045105129060307262,1344012992422486294958008871585589908982561201649193290,244597424051107799771622916636940865868,252573684006177816238196290913606439245,4480886232084468765333199606135119810894,8153984033592630577723019601,4482700129461215894136961126892461298003,89161234958923429303961611988374793111188594626906,8560440773122258826367439199,281815158975264327168581929053797486944,148461097313,146850484578,150606221667,1840079802724,959924146214113622600290662,3644632100508856551023087980908,43812342201985809133755960339599725,15324652449206641,1797660381556,1803565961589,133426549111,15320253865824632,1031704150026294503215483,1798198038912,311057201673539447808240220712296157575,148997968264,126769088193474859402,1846523040140,1852427899278,121503641340619854223,1834710438288,15223485031092638,25151980588367353846827924534792607,1786386157984,14682447462109602,337644682622688423273093138116352283043,121467801659600867748,15474204284391845,15421421283807654,123125328636371276204,15131114779873709,69235813989854400959545846600111,119089606531404501424,126764729727234609585,38682501290526603175637321275183071092642231,4721985020816235739213540194724495856059,32129357318943664109058115315831228,147386503613,70581075010332554258768285503937,1051739546661867618931141,567179788214572678761046820105851341,3693336544184603087,123954087878666981842,15025548778312147,15175076990783956,576414167304315092601760240004043230,5070913132336882697309108834783,127197027064102097376,8536047980341835442569941474,129132630500,148458738149,147386438118,69927305056287634861903425376744,122296565148254540266,572681748346290966598018158214353396,127161046494980149750,1051739115552189626388983,8615850366254026133736362488,8398524109233535368553402873,8345329897430965788102201850,126372767029025149435,541466486057549145621905579438117372,545036269375954353880857889208406525,546821161035156958010334044093551102,2504635751906188234919823548310125265981951]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3945390732564289145784518816113710263988164762665898179581338050308971949566454375672990464218950388913011624178751174887567086521314057989422633469079160563924654689230393486864685069845450657133660347751338810980426176974255245393971714484852368768386219340537161700803347869386980244146463063850441713055793579965905396003098031442784315689935840904034127179474421006344121789225868642742825403057553059098344388006565658598304122746026414643010863321625012893313573903942396009475665854418950085884830153301175735284976330806395064424596601846328040478391771210395710958213874223397328850101084173863812302990119871816082128016289077818525948838030027958320312398228218949615906311432268986450679957275228821487945904732969210063376804258593972038484479924717883615484934919142103003035721116487854327105222197907826530499364618569368773386851811891160614066525115917881941449850339266906069333192510530943712983757535820214449767024978230840388187801016701959112294241035986899142915621965025578415304694545517292036346092942426545661734281245759561383288445146738489657535479833505269244057825699740795071711718189481994465563779824642483437598936560295802242338812797505638616511062567058736518670138595800145879308198996703831508616934360237723803171325021622479375751317038720849893541114800204078459442153312891235764855720445914330262862304307611798063540262419578734207235374332990612393294069920644148553370528768715471840663183229946572541227749331339591096534253162185437844100107226088022366420276547719715509583607377638950793144091670214479902791201526759337342230019863609333799576945939745921954955112283492972460865236453814030940372136752403753324058560156330302925016046621383963564197046792413675231089587783450771735404148653017617980347494062146135328175702208990526074540176913389254111346978316546167002049035629491446970305849190384708719780263130050192461727672756020414278764606296336201932020007230600096920404026014505294287203366590971955737882471859962128075621039827716406801731281772871175632704890350669475510774180618394060356102954913146256578983284844257700016398194245772391619326059701135122409363289162168893315428966688266993505124497792358563548539288037370205936593062019727492180156390503880923200000000097507494814999568063844306845010279397511757521275365423902812913494300433405082402150750776611975546902474337988949945675521581465875958952682367141017011482128907009919323325911905208480451942153106966971856865079461951945770592528723848242514413609966648361285153070057920602609337675647264317883038294092779489116971146459362238663018607550240793170675226376153335626531731097670617782461733880373752327206266238811652020230085695132449428280617192013935615588095259708340049539207240842739183169599187759263264389626948389918867211609610712403503429011781892991578088082829108121596991330347589204823030759623347637587087545769269987929583179724876284734477843231496801167363002306576699601266915659228253547768406983388587243807159455263618764791932353374694200437425869783183911806030696721116974329209498857637030475026023823223333393150184705771486410085509045848571010609714313466848061885637217050110810717686178873960987825997330251492760593353715145871733794060161333031359280309646963569760160417438326574434995176183698092299486255984486340998251742053494448868466089337032554067928697673305788551134736693006725071197707443801070551811604589045513727769769878957619499525342918)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [305740289611161949215212099532488086016,38682441475266792854423040603865357403099658,128386126751916298781,8451413137669663191098036768,38944454999495923014058473184825893,1041729071504341245628968,121503834854666342954,126764681347112178219,123918058929422537261,4971874301383395579727426818606,124314230557874655791,8451413137669733559842214449,244591987909763624186192053007472300594,121936281575574475315,150607008308,127161042247548441141,68800059097207241285037682954807,69235813985132034476676201386561,20402606661,8533844405090736984523903558,1870148244039,285804709538530755002259443106017907272,15122317612913225,70581075010332608579074835452497,225985960004830868458990729612585734738,15623750214062677,145237971549,14981562944295518,69235813991036703948119510979171,4736615763168766612058005986942802563686,7988688514827532859311526505,133427139178,11374692336923245319910532005471452449430049393,14730843690865266,135576195701,69235815202176403069772645077623,69235818830280045900932190638714,147387617926,36348306535165232635871158169145994,200237143608161020100471015685572772423222267712145,14590089022247570,297767761025218769955777777254577214101,15623756119839382,121900248380509000343,54762345112,76006292801014731719675900597689718104484476097179,329669233399475295934678516137870135969,738882773297307725045615522933574619929870211503232406207181460150,25962128096455789640779783696323257,76006292801014731719675900597247140372899712733883,46710264508,285804709538530755002259443106014761670,148457951943,127596536656289436375,249914985150582943811691784691282252505,4377165559075484365479127977774660326108,2462637306782041491953628750174429647437622488961757,1038482426519775446143713,36347989618887512621907166960292579,118657212436976702183,1798197318376,314843287451682364179987028236702886542369755891,1785849221876,122296560900822831861,576495316749756603471949587488772872,4646336825053666954309271387596708221705,1845984662303,1038482372476579113145120,1845986104097,1857798705954,244597423456874819511891398246761239334,1031694024579704590013225,188762951406608727174109169737261257514,4480888184989353745416208901944534766379,2308641085631612934034811810755975228691247,36843219267795362675362925625846765180785471,244597423595527730689330853911855600448,30506011840789485154589468643824452,212692057483966287548131021742082003783,968383087201198362727240,3070233959825051595828614075209,8451637450077511537241461581,14836409692427086,69927251863552292394157164565331,127827493551936701394209200815059090861320110257721317652581956490951732506554413158863739,37484250259842012506902998250787710,2504638410930206115896554092240310257161110,4437086614293784211702045217687,4833217762395335503453115126680,249914984625687902164601470992006288282,229802758305416460281746265836757765648376350916846425962260382158200019981272,64551381168364061853456919532507,4991683760158820886944415486940,25151445798269497118827035401327582,2463369707872201144949461135736944555560247511585759,111273696887662824231904,14183886561088481,128386078372599272419,69236451098485560043946663580650,67037232481264139153659410846701,66819355034349912225277164983278,2479444575611346876162008233067520355729977754358772,2487482834616666842212128499647459912338085383345141,2495521093621986808262248766227399468946193012331510,2503559352627306774312369032807339025554300641317879,2519635870637946706412609565967218138770515899290617,110094114126028033594363,4480845342746707803565624928476527203325,15276268031677438,2462637306782041492034758388589036329133411494106111]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1952151348557536715764913340186188173399892408590083648744787187321703219186740202426649806241588636505946412380105703124136306854899851336264351047397343786323169808827522232662209097857511579170663591169357053026818210045626633050707750388472854064524344244665568475496150104874158962972373738698349666045754349668841388769956777814839050132139284943939283524818887522423506754836858627031290263876469996274412892154875585581577797762569822654415715864769187860249754448162628980907799474592041772048974391906583181901767214121704753967303980257205227565906867437378291413955690213242538441380820963097984949871537789380157345954716060691730593503265994180754376843731467863520953188534886690557272104772432705514701780622014722420629440402754965154695702387344866261335548382557996040723851824646032685840917677930440505322125914113478387960163781757994835273125354097928777594578601992024631417347385874564567402452875504255397665123745544014385739750892139174703176596504487555336265074097647951244362485074823414897906962645626470886454675607721238532254694627535631277937795393807383029237293423116198141016902291776654850095973659520635770896714303393144532900285353016007494953169480684967622868284009573515207800339078790908032077931791747542210980952306311661867428372386839417427139480663042845639277310021506092760521444966159685601829793374721677125938298934998964953862263192576604988514596373229090156134332750136155934648140544556989813631009761037247393848013108585419776768866307223695988947244746572248928585873406253978261928539579176086940462916409172192722108444929082602209960341557362647122479448080830917320274280756657242439344399806455020110574278765237004059111110879905619575567373339744803743061730740282224685738579535695978229216200845050741281716895097720248025860429479986064028008972416003707994565047602933543631326448935904813689074792705250428996145480114882384677151900777271423456149476840851987855650767329416761821927297371467140411214841113535903384003009619291901342365806290185768882719988439065897522713745206199393613146134091445170350912966797752567342248019730085402610464596012724862711447944966519653801312112288000873656433806719427844769594925079224086808856380134711141728695167351536526834428031602422028161461884250329914784030095291918218557631777888314883755166293901095297285403290230126195545261055512873378506324367480668778362021728900595363436562962475572864141392023870314849777589589276130870336803632106567278285949675329243719322775584924846830705729380438904412550056906737170417490244466310060185084810722094865926882163014756177282249598166442076379681260218967291299764557961558162224723094620854474809884205590164530543354406017416909126847839863691339740220657551522265050230562480684333982339286906463821717361175702346134560861965921854425911129251713284668521763007302681135013705065225078864918456824414322242201441900555482994819907186059223803759525619787899304751821254465752739837627863016128601728857268046058844353034900256761936789990624944002136491550825184089400352817139035367073694809620500609940237964402356665345099594082289518479936678629489950837672376204036843977176903254663119567232114386778033004956499409320329721665950269761172420032806700528632759426223801)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [283144549279841255679351079270186554384,4575714142308998702820921644049,9833197860365142662722582444608522269206364668666198791194,5358039045545741793034449818652,124314375698778887199,1904775372324983351891885083626957955133112950715669356433520154572454038111097889,2504627775564628150260699779065922270434338,3169205088571114717585278276644,147385455654,559878120757249813249022404493906990,135574623279,2308597880853466532602515460541891543831601,20317618562148565466964223804550164036153524618826716221,2177967339659789561440058879420840522781761,4338039321449963725856814863426,3961699507091521129016755229765,4337971620718603565688125330502,35988392738107821196961038655267203012727885,220668398865741643899659466704970716243,148459983956,333656836336446390633125414734377620565,123918058931033347159,4912455596463784758257938601048,303472702211391326654403677,303467979844908465599124578,69235813991036703948121926898787,8451637449356935600889205860,38682441475266792854423040459743572257477733,29857420400348812579478538015904870,27585869709377320450984302746440809,30506536735829361033118351235912810,37970849813664483375029323816408173,29857420399141067405525622757692526,36348603640773775629367404450026607,38433018487753313394195782588405443281425520,25962752096817538778953089885312114,36348613544294089912409603643020403,25962742118342495460176383590798452,3961659608259324778411347678326,4912437462133768681051288769655,2693854246634682870958395888761,3644650234838908665829292250235,3644650234838872628229737813116,3644650234838908665822849799293,3307908780684086572791647114366,3723878398533908756916214699136,3723869935610413541557664486529,3367337155829698736967937299586,4991683760158784831759117456515,4991683760158820886948710454404,288462110706147077643479683010251003013,3723878398533908756920509666439,4654951976229964090230272889992,4654951976229964090227051664521,4753961791930654664802058638474,4753999269073784576075503768715,4753999269073820604872522732684,4753999269073820613670763238541,4635142517454610866996138087566,4635142517454610866992379991183,4635142516864261006841076126864,4991675297235325671585865274513,4635142517454556817199781778579,3723878398533872701730916668564,4338039321449963725853593113749,4338039320564501984921908876438,3961620920271913868842934473880,3961659608259595000986596545689,3961659608259595000986596676762,4575694797429831507103957062812,4575714140242945341170752361629,4575714142308998702820923479198,4753999269073820613668615754911,4753999269073820613670764811424,4912455596463820795857493038241,4912455596463820787054957565090,4912455596463820795857494086819,4912455596463820795851050587300,4674761433972263605541853205669,27585315112239720600590357585597606,4753961791930654664802059719847,10527187777519456040206032219439163946605876393,10883939814321707678706251463424657362205643946,24443010694355593273983278281930270071191999659,8451637450077511537240413359,1762224018612,1774036620469,1810011362486,1810548298935,1834173502648,1881960846521,1894310384826,5486784809631421341623958738107,44785719597174923942692205560665276,44461201043516497215909049540089021,44947978874004137306083783570953406,44461379309302662587322272380753087,44785977091124784314196519618745536,44786076203709068153779755927016641,45435113311025921607346067968169154,44461557650050641426996599906440387,38803181887362579871762539768573828396356804,578212002633638396551788109022762181,4736722380576216223084564762222084166854,38803245693227757678421519636638503999542471,146312172744,5397653126802873961831221793994,44217812128272677170821682524656844,44217990394058842542234905365320910,44218069622222537542325996582737104,44218049870799285927118155486926034,44218168734806821381909232891008212,138792113365,145236923606,145238496471,145238627544,145239282905,43893293574614250444038526504080603,359576944572955039761373216648038552797,150606681310,5556109451831402637018309694688,45515886342906384077954306606961890,45516064608692549449367529447625956,147385914597,147387552998,5437267208060006130627993769192,44542588175880964269109152603313386,148459918571,148457886956,148458935533,148459656430,148460836079,148461032688,5476881289317138299424765744370,44867027501375695995801217406473460,44867086978116139380684467528078582,148998231287,148998493432,45029286778204909359192795416761594,45029346254945352744076045538366716,45029465118952888198867122942448894,4482841781572202090898263411151802995967,126332283006326478080,69235813992955435547764557419779,167520751251938922241564834852409669123399706701954755433733,167520763224560335256324199232987388566936011337474708182279,123125328637445149961,11245419126557709402294775798912601400990466142580114565406176417037,36962998660951939142250800645802330245305616,124314472455802131729,558093268712135992523297119877666067,127989809983096886548,8615846824533484254498002197,118693294010553799958,119053577582696928536,123125280256248845594,1363491687994655660569698359465573878940638447817857241853302045,36843219267795729181776880734129774940722465,36843219267795768795858137866298572786439461,168599646071640627519988157730390065953971755997251940488487,554523564621892117937061686239761705,554523564621893003380777224298435883,168599664030572747042127204301256645119276212950531869611309,37202557447264359055945085551459665806038320,169678558850274452320550527179237041949848262245829054666034,124710789224084608307,125539504332078912821,125503519518209742134,125539552713275217207,4586521565253371375722615702271308928314,127125013299914675516,127989761602974455101,8533633080181671171888518463,118296880485785015617,119053577583770801475,119089610778836276549,120710959421247788358,65442658106082417486884109423943,7991968198422224904444122441,4450269448009926083992210289767984797003,120674974607915554125,120711007802981029199,4453598765664926688139461968050586981713,300704261058283446787747518862065660389543253331,298786750894781312776087301023970678516867601751,3049092192575986951805936803254530428999001,2967424424514961720574726897470906058249564,2989202495997901782236382872346539223782751,3010980567480841843898038847222172389315938,4476665639506340921022762554724,4476666850645913939685159310694,2308641085631612934034369088898206199453031,368213356108491385600665750834849158505,961889436930902973355373,364890286119029095918406233184148297072,367548092994263448296351810618861720947,304413576891686010984105447355374998902,304413576891686011279253352534727824761,281815159004980933183323050765439997306,281815159004980933183323050757386933627,2308629782568803804637782431802339120911740,281811264752620426047860531181550572925,32291636405231357677767748917237119,32291636424574613711617968346076545,40080557174451183692190109838808451,36348613544294975410179332346221957,36186334530542978556260243550868871,36348613544294975356125141701498249,36348613544294975410179333151954315,37808897577396936539983683141571981,40729594281769365617581106336044431,40080527450592056827302591338059153,25962128096456232452716146101065107,25962752021863695240988312292726165,25962752021863695186934120842270103,25962752021862809743218582783792537,25962752021863695240988311486993819,25800473008111698387069222691640733,38782482959815115313539482408293791,36835133924361464071286379633546657,40729594281769365617581106337093027,40729594281769217737377141439010212,32940435828060668482454060588438950,32940752740710725539804434764240296,4912454387537766925862673225130,3723878398533656487157964772779,3005520094411442905564027346306787143685549,3016409130152912936394855333744603726452143,2940185879962622720579059421679887647086001,3005544026357473576047363135114132470994355,3049100169323353699370675084865398802060725,2983765954874533514385707160238499305461175,2940209811908653391062395210487232974394809,38803229741518084215638617454737763683702203,2967408469316297797656129390274429104002494,2967429076082324593615180072895991424292289,362234994638955640049776236956856423876,2967429742644047912125308513112351477241287,2967432401262328468139465179081774431311306,2836708798854573780420862062750483572135373,3054520755248058044302753289776961766135248,3010985219048204716938492022647257755358675,3010985885609848797614699641591396532917718,3021877579969678622293605116270857345144281,169496124042916973231889784417352586715,29856826167367814509814035403675101,212681753306747125441132805437084669408,1132580026283603082657536178681931587917282,64571126554218657544724111562215,9278111914186125189591546844328878103845934568,175756991068504940342545984981607121294364928513514,6277775275733387951605949695092331403087179853724161775084,8615847119627069160855279085,1051739150345100409542127,2415140153840281348649304045378882678240077372560880,220668399459952862018772237913366631922,281811994919366157507995793282596869619,7989543853457017524525569525,2447661063330048512720323292452462393123468067575287,19721992341941682805469672339437155862548620504603923965,11096965123501004453153829923645487092646995685423230816509157807615]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1474368341494415508978830356954410911579400563738750737306947706536311971076085851685357904937738389261175354557085918583576516650672557691664897606795457501380459791935679045326791567684824635989860010522782228167755032237676644852659394453142967968060007435551766086879037212615406531157781963505258130135204203273565669072691028435781743466448244529901894468469086595863310435042859266234858901686955267938231978658774238972891634330691387124929836096589990741789934236602327252083406810339115154048047451523329971615184678557326313328580306999221956981021543070119765959046373929348241357565568374841797900082032885222724881474456277502283504886777620197926480867193960680624735702901110951928048596559295302209426386982616097814723257778638218113429772985856671710819254821592783138237377404794978340470217556521650629186691210725576655256681816669046440629594026462798996916944180249041177775669312467630670683368264312216468609620734779993546625533128952300125596258167135938468269859577865459132946641058395836434388282925793855182961303134027322013504124479944907686944624304309863713333156364293947571273678661108402097926892612565354828729254946237499169090350651806437043256044550332885121200872331281232220847003010807070975769580293620298055637775548413124142459642901965310292567664163713778426977667257586390180015097969373863407614972907038952156162154844497027986855516063028744954637441387988394023953614945653463979652159266749538289928151946092868853250778910394303106647301019753053276230243725413117056877360718145360054841298383805693991269994900575209599311732836036204034266301561116399835938942760260313512486919656997865422747481899060385162087959037765335161729785928445699803612595539554570878049950232870363145851866642469118624385645684424564933443211279092530011169328579145187446322745988738415631158964219075667922765865034280250249233291084636848629352903997115305979384472079421569373543620967933979630955739815847630472019842572997488964433793618613990963293277411290188030351436338018066199133919647196267038647485648035591721308431089089154204503377054879316076384745497157042609585563187692842696218875626138366560737964041354764278192621167353137617340132690209232484564598085352123330900318050828543202713887672471054000961937932266639768374339829570509918449867707037822138960525577925065991985653396570900285848731134186054348595492609934025166700529587340498365997958641495909948321602738662635978260265314668840509925694550718601889482013416355084783327063272865541061958011336091942904317838824763231678746919406353630891671040743351235051974713865375407362464954391443100627316895428803109827412354048980143497578214624544588253673490470897297160144566655488490691884763852848995729362874174238561563354849246952061524399345753921517790504794171807186557433447021891624023241888695500258500623433301397487927334087763433081730761340245824139201416180655273450137708813615222309068778970252993612891296550413618338271923445249871359546726657850164453106262437730005389465716803513593424545747322041684638403009580477973050070794809182757909230207057707325126327704866463494944879457748743072175152426050035054115505462480111971704469041756506458714886174838599445625740883520343613062686968957182478399394590490956851245185575579623148561193585904084627018599987302803287161606892665927198874353733869459167678021194526067170121027860462755114962187351280955404908779912293014231158117349404526081444158581990684378866288636099721005553463820518874394398899904464049474662340126654349187014757668137665564056499492085833939443824500772170046953827403579504763024422832057082694071985748358932962928751668897156602351388311822195942813851711226571822464304434016781659903399390513854790565353192247263470093205774406926607064783004646378996814525681885765242983935600188196316699785504013961743401837377031507886795960622809853594794705308533)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [8533844406189608695457748494,576495772311708179106422151288788495,1363652269184005917709800279798043139673319140159662786395346454,37970938956228087074861534895805977,4542522854356996415675414636410017584668,1051738321682768973370916,2554350861391875654152300898329884454935702467024429,64551342482737834185323328935470,8151553195445514046972728880,69909257002875334939249959605810,8615847119681389467405227571,291121621600943313329662244648699139638,32453915548341664379848678221157943,93547479535966537291890929591956359349139234723385,68344497162750221343874805241404,29856974733472189069246165476152894,317876058045839865010221306329915910777189340735,20712692780744147975120977248483694559225992342017250883,565232676908339335781865885956937311,547040583466300097239977017287218790,117417871476646876775,7965365632212632336587396715,281816538179116166556351096657953429101,4391782442639730035315768994933244040816,1051739150345117590460018,65252272841234244872065558091381,65252272845513925525963193030262,8534839054684247048303482490,7989543853456819596862985852,1051739150345100408493694,7991961705168306560635377279,8151539913357442009743169154,24264446803861636646484208997296177456708097669,3724005336778040008708384888454,572681550304903623136531133438465680,4393111670635514933332152483247663748753,70580908382810644895949970019988,1390408047253797291602844205961731524133072600170944281306044059,4722649634814009722271933780220228703901,40242836246231324307301269732038302,40242836246231324307301269463537311,40242687687381390667784776989447841,559878120758468183801602772959041191,1393962083591657975272665940582864705296041,2989207147565264664949718650439538203858605,38944752140164938215969236926338735,38944752140167004341403877785999025,20051239430799790098600181884711547507184257189209020083,212686864563100137711684613937781184180,559878120776602071095822210579633845,3644632099475280368362979759798,2308629786381926526730311248731898985584311,44866611522087620568610942036580025,297767842768886324823196557418796848826,281816538684202956582497904739791148731,565394975812547989158280073147684542,38944762012252738395126713922524864,3010980567156293577258751758876491555903170,2308629782568823617723482925987616550819523,8424816769656296485252339396,8478009210553350222332925639,1038482426519775445096138,311059879060554316209290791732513969869,112692685562221422453917425194896618833640752834509375247128274,420225425039073637306765185619518162828056178760752179265482623738592847781393395193569,169496773159262127252953691915801761511,4482691348861447499631096559309519951595,4333299087964581890869832687090734831340,298875953875575435001258395411419132576358045440,29856826164950110498593756398720769,1041729107541934894618370,1048517509358860717889283,69909257002875335211928843458309,4393631044447306821712476560126812985095,2415140153840282015210809400599950812530511355942675,576495772315336434556851234006439700,8507248038050211569595914007,38803245693227757678421519348375142498998042,8507248038050141200851736350,38803245693227757678420338630653635521320736,554507184524500572511243687988434722,38803181890040095633605428129895940843411235,52814989878483836185801756196552208837461953440467036442991793035467090440646399797,29856974723800044138110248872810294,4646863663891627600460940204167673255738,124710692467061364539,37403100767231881279788628933220172,69909257002873137187027163322189,8533844848983537250784548686,161562561265188049732697185686776405361684898526290459596623,123125280257859655504,8369173125208409307160057686,21268923138627950267276329494016416511377334763762227036,2415140153840281348648739536257307215911601737668464,4646878104967265400450282054610588899198,51297048954964733544244289031827006278113355546115412520795457493764972043397339016,8369173124109462812522026937,38803181886794910097021160862064380637222843,329669314529093158654852810641228863421,4585639426092480403277681792958,25962752021862366913267822138005440,307071221517524085315119916800511416259,764385595231816624923789960845096263704868154023830504085221976623141722056,4677450348870318467740678905837886707659,2529427459355003072871142133728968144494805503285204,30506011845625926320801134388352981,764474927069399878960349389390701086275497817366304875838046248926206597079,174235018351640168589523038835867598441041281364240129365976,68632568485850696942268275003677158026220953974084047243886443882032795135863954368564776084009228249,573443287033259053284940156826662859143651409608387603559353042035412590694512529968784401063834032379876,36348613544293647100473243922864101,1904775371441559819502692918835309204761653692801927407995710675511650937464788967,1904775369895541628509401025662883212378552004578604920952415026826922809056401385,8220472482994982301352225524456548648181147487974772872919184248709529134233636728598252398114330174111717356,2447293189861561212849220602577065442344032253614065,721433390388509215389261233564407209426924819348035573,21268923138627950267276329494024885042862877121948162038,2529505155020585054826094090443733931412587174959102,38687945808396367648479787296114101257050111]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 925949859419262104869727188562981529437863246619761415337955388687480570396293721631273366648042208057139568738726430959144048119723519645803244833114644126776785900361490960393049582866172408885358758441211578246145667713866096965405709662583909929785003110694956491867794063401086674458262330701554672653678798798736180187781743753118174297421237759683774889714458590536687188015871772497638062366284019637377653576142331233470311934326090582390077559505986670520141020395152537714649726400940006407565217976007972799891783431425949723659256052241138125951145587434397179053022723676976737530965871780679163902614513553031574257066672220780243088529028870115712963812089273429454308292036002124174431178096723081808540459928331871664618890050229537398212374760958892356045130766641313747639564996698887521744249503808024912699300761074434024563397798612384585987286842690305673772852878979377742467507148887477237704684324253882624958797570795928476680808454205483365943142869709288454981903703105064547857473214523177796076615696798056905653307109371084473580864435543925843955669674563181450978320660323654504150905871618355134400179608036794078578061304590200739426832947912456213014945416082030474585119667933195831918414635930726797023904300214875912989713230856601084202328000689838847398281513298702209233457281872731806793470173729331856210101647483976702573061161370096625711214767431168340508645815212898967735051158286831117834677394839181101222329240707614708047242033326804637472905119753391630773252201243513764735614918773182309498338832687820000022079976953764191968973352611187201872649509462813806362012960476566575435329490163816403737055823634711225974670437067603608720475498489183573749780864725938062857381881637127633196407548539615420684229561844793281089709221777881296529429121975798494036077657616383453580257315379280236114471503876925135976791716545171103884221511361485430603775098816191366403809058432550694205579633500447765770778128001162640097533572970975457492689625949065460253386686202599469175461533423444013271544656519883646938892224966850051923205383729163445404883247102068555933438409182088430072003887695863891790464063562822970528190379804644636415248332911039956324319194963928072413496623106142973869341660772533776136014448435717224961436997282842491291488764836795416312776941596990306345407431418660872334098792851106352702148150595431633542987470932023250994755544630758834499778911254868961766251737936852006412269310409136399432564637217758182742478171145930642127150087699022204805055633961526983039751221066043368666559653268957054757267890875816251888509742991915264124927832138819939833550841062882108236232006860466711675057359985442780137317486275664021208530292865395825252713241191855807048873238292095953424975030033690488072108250638115735268534285084981277656718907039463657918847980851806589233155355558679091033841913055902938314519866584900559568723950793631792160339553852831508685897417041286574741127349276330330685205478146942421050974756921137615497869598052801661321435202981625269873534029567218107416366140351281818944598224368059788320807168687169882634017900606043258811356324452985495172837842349199287428713503755505061760271905759983954480660704109412177446041467423262007477028497)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4722649634814009722272059883210698725376,36348613544294089912407404619765768,1679253699093487605404628431961561347854272781555177483,570911811031784087508575155484432403,3442984005156484738318853014974159322264840653409500779795606880698215656555377536803117088,10750195229504924530900638385899874640948467749,766329989535126038794415965960668622566054288566360103,6277775275733387951613925712262623883757730664175192905768,2529796759695499385814474829398592498289976410544183,2447293189861561212849220602577065442344032253614140,38483127561227945283667802232922775866694996207567785521093260344964750433943950925653519018215760441081992419412,4763902792930310916362976630870,225978901399467791160198382917081765978,764584155293326058725618134878015979007771191691466989939511652053376866423,317876188716927786628867845950215517285981264001,38803245692984348953718776250015560152553604,20721706229928632769135362788915068366131907546857347205,334986226591506929301735660438549731477,20721706229928632769135362868149275509494318279295408285,4722653366836945422578571457546304428323,799216189636168608481287340348420306209100883478749009095735126907669997097106859012697121231816676109233504758190718905722477878003335263390225225350727253140543820,53634490576891849156900576097030398187086899614543313689345352360018470412018318570313843963811794157446854185958812187035503843123494480703764026398166533703332821410617721,1984889766462935198189822826622571843875289729471411487094340617459034669498494813923944575159013974349579128565877469205940022779450575950026552044281063372398635769826964603458533403662588331,314495450295465962235179773320530823314159405543388780105885020286154365314051259653063484677845844071683839338469934827878334007232010742,581550742754586955704164521163608226801975475733052329563979660817925420114184830613571279172206539608164239387592981355993599]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 13279133770963647845131051534933601645302614329695482451564250926028525620786350680407515649674941440201417462882649969940756924573970712916881461990444466245687818632722847410288997803788562650005014771653344736110841472693998485404024878052742265009444207645854508475052727684210520616445584676194351996189495807531099026958468059016831536731861792086800405149600538403800017489409573875627223457138933292501944245286873471175979128282376227780944764348510154329470338296009412048803721991141008586769587137005899486873551048601720523035363639590570005931143901660646601464879640800052623609279454125861320329313086152979622813727609108007981047817258306662609260857638934465665347171336255969328274393995858114946022688650807966283287559509517127367277696473326095850790171243160036042787037424365509101207163160127124979122469470475266097513841269791665702046594310049131510772175796685330202067088296056144843085597627625931198879816564191708754195259544907598797523413775485104847301704710473902480351163331138566617160490117098960106946218397499303353714533005951586804832792472251031454795155285572378162010483010463078827456317220355197065016552941824386652495704648023688176580586269651693265026152124697966782183701454929402399958188483074125586381459236181090754487407306941893479965127484673071928333391039340847266769722920839999373596403635732851106085025576504407508622050578315561857989712268066445259591364567214687102278658189806228031922753920042283876820698864542639058205386586450940099573205838662032893417977215923882546616682501830129035597577087444202693083190021847739221635281184525292783348293851102226320002318870221044103814200825209381361621618600385224614255515965192217536604826324308981291754116269163705308360542355913144073673114148290624507641825492562084949380788780211520911789463674964955940473709979590815510305667470112363801448192955709593365495810176108272806702287981465406051436459615143213723211414671315237360284251595530231256377217414387253425020842633774148603009838910206917463829145089808357393523483410275946084456531552879812345612798091555130319200533034134826100922379879382920575700723647949938775374657569753555284674862738156673602536031227649444651929529968947475166981499479491717583203871528741685373366066817021468186511501903333804665936255568774120241933398853911822035814771892390189201058202065790689198615451321588701725805310827840469103143415690969554754307914110255685230993542757135054390368167359023717047847935940906361560691504836889992789122410908087651215796113669625507967490736691204536063188948061727976311558564830254175431109395854909026424225635839745881784243916365786012995885407173018627572411714490076256620973503879221097714618512015655066575543543000762992200193790254600055215972467734386241753517749543121357800580982596960932)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4736716538915394298952778425544968346219,766340221607808317678741907752102808027208518245128814,570911811031784087796875900380322415,2529505155020585054420426091329334014980313973168761,38803245692984348953718776664379711219473018,570911811031785120832558426624694907,2513356830341779156663386094637692055063538621586046,2967432401262328474184094277154920304843395,2967432401262328474184832146917868686908036,11317821728814353532897163339324683649970387982046727962908306807429,1390610165232238099614134030763306738370638847202103193080568474,14986306760811437010399322061586277735288272090342785722812279597337596631657336219756915094297248,1904775371441559770137154464688063192543692725558326967863004155755809338797693602,570911811031785120832488057880517285,169752217435575359889763520031282538038665948287669267503801,570911811031784087796805531636144829,138254397739697641925968771811755956926,1327740406029882977559794104517733696351095984615365001930185410,93308788476830484917596563421221321950476638360880702324192095944940232,69699441624735570963333232794328,766335836032264533520930661510751968236310306984729309,93308788477633953939726058558992305655103211231973549628697612923280098,4736718648513749867438674265843366763236,4605853704487640345413844894194383001926310488451914213725425904975075657965674612001690195464337293626678005,69691377136631531492494957648630,8369173124109462811448023800,93308788478035688450790806127877797507416497667519973280950371412450042,20051239430799757428834501483049223277414307628667476731,40891873363218994166102640828259068,28200955834949338238780720845145876419779606481029963535556253423530353385454713963325063011082,175401517386083552689561918865833988542398756395788,2504646386298061983148020118602669902371600,1436889230426796464964228655250209252182439183258589969,222816413831414596428843492007953677223316920378520707300226180544410979223425801035553555,231021847237141306559316901635811566345343770407887590482740189002814537067841289368332515363887892,174754531312855048850378423954108767969819601805098507279126,24665990914442893041162545829457291687306369815,111085747517962432178375463102555456231118549840726582411827992,5546280894216463989604055259929,220668398984575424452448907742681635612,38803229741518044597930287319503132826180381,46359081906268142664059193870689170400140595381156995593702273103744683551377030097382167961652263825827931737862999589886755,4605853704487640345413844894194383001926485741273304594742880545813201468649577986357477412055193438067465001,4391781955594356991497719325428530912045,311810386104683416773501146569926058254933203765,4753999269073820604871717428023,40242836246230733993472114470329146,547040583465091171420362388112513855,2967429076082324603288062675563905038326595,5787361725185962923444386732569228795352118230907041454916,66777468166502003115732924734289,32454083905769155516292615970757460,362231911494812392124038972763471190871,229486150246083017115684855365987063152600581463843005243489092993632905230907921923856366594792285,330331980851130362544312008465672575841,93181479624086525072266518985502425282892467149667,370280310813549292704875550878404883750374480159137378688486447973,24665860223416713844063973354270979735077297010,8615833542823565050775149428,44461270376625900805450058683554677,36961719940942547579719688755392790588660598,7991961705168310958681955191,123125231877737225095,28272963882774789978893317655406653478521814471431749179890995597744642964,2967430405310508553880243159746167185709976,534546619115390932370678383077268378,24130440885509397991140030107627313783273266076,86238410063006605020699875495496520459366093429661,8451637450077722649916709800,35988370805846138371334283936724906844232618,24309206231140994860516101056755233255442979755,5387824571549370783819202304940,244591987919657471765626453490220309421,1355845140935403475401934685164535746665391,37451935252220782390681783303222225108704176,2308629783298970550369242567064440167209907,69907498015659915682935819312054,69235817621356081910089396624314,70580937397474190655024633322432,8533844848983805534307720130,70580937397621764607614309735368,13364121469896076758275440515008726061928750348742854089674,281811264752619217122040916552375868365,80553924677041616943078183348073366783196692958853518541102031,13364714111732348604591701054101844184423554263557134719952,29856974723795912049418941108755414,2579199288339713026758921670122583612676315926240218,3169205088866370713557492833243,169727697494862645229216910898913467863844635790083688111072,40242836246231324739686424162868193,13757311338027131986204800709333045023496250498891038497763,300738980751404878076663904919486010218451704807,51302881984110765307194011439450891939137172490490547422494425675377713655077510129,2463369306447898535656774557263187660451923821173751,1390564680665794629296280941650264915184833015693474478143151103]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 349759999129269544028562575682168723500202428215149414320486412609336085868340800042122008957016645280846667156248054839608918737862804235468438453971437249535202969171385392756238292927438888532700787297785996444370581339307898024917349584556337461523182901712058741601830129541290967385524810046944382080493300204071764745318482305671971987382627228330593947630510034495393409863295073861514843671724099036867964818230267448009873599206164996299409226562779342448518327155456822741193525546203836162524979731610811988853753433629348060127360913170219497008256921893993964190736217610511005596641405614327778428493852589566351348501883390173012049680100055884551165123401123218742777226195986266947804467468525052974648475118720320765991880359601594050399618688328574891459587755794374328144089642148578526951607544337445674186648102873154787634184472596386418106462993562330395884942834604241628893777574719870257576498874239675272481235029554818719461767785977070450298323550033652464826772870946459161883745592276305569466299933049455460894601914590157405908652968031113597924317702577074697310174200259440864019900642353818711461476465616262831936858157007591698827274638461875278130193484292070389644033829837267504820441437800168736088141540420766202813129869373269992657765818909956562823772191577339619625088038076237273935327235036493341535532082473324673455822363547707315443375799102896005833707095395554148104863114127035886108463579286622796670634235642644256950681170491386934893038019216739138258551778933369350011357032234191328766230795801384961840813088896827779071296571440540319564715521317063340040575283252431389841162744050190551302940182994764654728898099761927709754023568759214559183711561316254004163802763905768156196208592591339758717312571882249013612562119892324138289139955254032001706469876184931435749283392442490411313959524163605508723970890588336249337880738425822183255545695628614778472399643186957925112485829673240657416092985169758015986215383480109217733641028388873530672047765753632107681903333034650322800944460094376506780897464841819543821318842183061601948360799903989256624518929879550360925027261251456543409607441102756861079425077679114478407824253647046050760233598884388940213514484968051493694753414804613982330617021516073533709612981340824348676702766125951348034844002083810716835215779888173627652583577070097422656522274816352098258063264940367883414275651825501748598441197876332569872634583416387111196332180910494358037172210936829899204216850262587259061510028255716449605839876266777986724568830958187620866946360066189662836807589499430968351107707960147254738023452852593177699908499647688551537939911020235283581561654284791580371913728398972394583002340483350763856256167704457828449474068202060471616412489634131778534222952013410118239834979142291370896845699202799662389175233349965260635230750734738602058634472304182026005096665584371757964940824775791673581469477193237481365455705468394000568330296890542597650280984323378118170487431222475908235027542199495633764198187621645502695666659985312448640805969380286802755339888143775845654662015537186067020591473932187837109542349573691784958064855735781108456052932652547963677926208592589)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2967419105087613117273942953059006972075012,25962752021862662169265993644678151,764385595246623754625368078311044963404080393375235838621822299069214727176,22167975308038703154684886899634257970746989577,2414407975773923857791826499897623221525547006925835,5517606598340709382423324891613485657693107078618734763021,197679471065083730785768411406730410488587597487121,96083386888534760915270773686448251870842686098111041147584286976416794,65252272841234244674155075902491,11728929063541840933138914690895501290158063154910626165740672949284,38433064346607223384994553680562180223671335,55441162913014465451587060582006927218492805594496983378479264250258889769,4736724327786591513478630894235364531242,3971621164245460279932369247275,578198365717096877491844785788263468,8615837084598515163938790445,554506273035526762797588609878531119,1354809745393306297428909847422746642773995825581834252491267121,367550121552175152984178522314863156275,771894695271925661141175589101884641993239377931872445657238217102471568437,776974380583163516088727569416520532726243394135389850161837834931187850296,117417871476646878273,8451637450077652281172532290,559878120757253355600389289494289478,36483881088326772420108729667962225205812305,88819957362172412044810169556476678827248015417282801210304316687096918,720103990685620519046574994043286636732692644342923520368255114876928760920,3383846873827968605270435648741277384373972143979936842856291264207962,94521986082274772361382243247381330714722271462650132290057730254806119,93180542758644672732245027974474399028054588234859,2480176932252467286317821517381621786849070605802605,570896480361783624690214555511233648,36348613619248818948144110744542321,93547211823567016050057733042921903520351226272885,29856945022911246220119567628672119,227993396159517166349594043200043355331017370773728617427341045831372307012730,40242836260739172552873922518228091,36348544258338844324355649970379901,3644650234838350151290476469374,244591987919657471765626453498810244223,4736722380605930410362078749169836006529,786912895322553176508943430790128243112419379193532862222228349363305946247,5980295741405584177516350774796129685257188516082950566418112789072740727495819,2504645057800341886315318076258040196668558,235593717817999194216344900756010158572015882443418641306667459548480490480834068931965531570937016,309093609858399806513993375087329785761717644305699280451521364200114474132878215179290541935035709811937644650798347,1057566559830533042150567882629466717456694483861909460336255135763789016115062400097505228564357641702465389829399,32453915510862602248077800548441369,1048517509090578806643994,4446990139331046305495780433247,69909253371225737901083247812008,2532110859325752045468486339233063385239075425514114675803260820706539454905048303872060480526809271457168563023636438525,93546141333346325454221347670923564426057192939007]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1162392268459731122008049166054042906839793338218417838211624994686043733632147787020732579340462195328202401808108165760511549850131292346605163430613583246869701781962020092644377874818864713706396913033263840996131337081226383595326401918895635221859846391063563105006834651221591106253296963791742204303193108505684310794652639223378757244980627336482031287377358512700712262651574729995186305575402937655130459861573555349835670203328141780571406279650326556189722457690989622795851626769354433392917105256932714755524004253106181759121799740621141132161929419217037111594672281803513335078195303919046908882882429256011419037116259532118298644932982971602198729169592770730184759157285458479082182427641167526820240994253878082276437665811719887627092839156567971710674071462326926006412106270849934742297535045144350726127570014332821778279562693402271917311465463272298153215821712890660545763373336481688807109896579330416367255163273538695089915592040545753439779267106163832556485041784660063421701686279974984939835193968544444582610643281323284367481686943029911611430913882422521106604506885216521728004289149700507114362212918136732872861420494508556475145502795513208099490666899387450339630742607289240026995491331667531933588785494764705127834609082380503961971157572693919494022249323034422852848230289682106169117359953196909781325988494694810088639011983634005302911827378601010980084842825146717532613991880169625665736490473697282369850104757002964166330607469247228774028935640165406876531978617775760454073424728520501085366160096440596510083794122154534503806487250003303165090964106669063419097915528686097597268347198725080170225258772124589828151412825538522380555707556609867923818511025656114150557209727529810364149025469451383184892977852432291022918817186191685133547936582594348508714939175347669389151172752477801559428981482890617573282450130535493460154830758231240520969734423828222679684652367099887838645369467332945784904002647999662160286508304334607957532840715688105646244679687459948388619635166376875967700506883889525727302950444430495826144291892566119613796812810566164977788136002168579148862833751231323455947424773010092786382512359683544785100404234032512418633700835540400402858743991648894852492699571811943851898044345016428818960298940873573400706413920287121580447381956310639681524862531714202502770668240838988167232607963238088507586737405335885561990118889864255740880784082976985912492537010094406070773696797158807422189920195136017333799043218097978709924671907946687057748253213434194373203557837541342084448930960441277726803771439610581100766428692938206453917263170887115708761511132283920984584613599248750762119594042668883969372857909703785628518054274767492345705201637053699855636471401961174582397930310012532751148407189980335562345208823587836156915201046953031983870455735539683038529563111457195973297070523792514168348637402544059807457805354579331320486443868235106043586168231279751041)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1631358829650352800327723979126577397204865651989126712,38803245692984348953718776574292325509275390,249909548930010604531152761171725688576,297767842471780715394705291442469248944,11419337386788289903666587921644752634421616567,297767842154857184857697456816582467512,4736724327756878534389499069343697641401,40242836246230734317731287641006010,367550365178822037176870511019734179772,2983752657563914079525605433753552681410493,4605853704488274486935493677719954886679786458329718502145184472925548860740853732904002677627112932358856650,37731153547162749709630217373240385552687611597034479156106914273098743251570880297590318530477487466047166586829,993532060070346896366711285510655330444010671800664090018226098027275542843948832648157499521956062615726777802705,993532060070346896366711285510655330444010671800664090018226190815456869117646029293251080221511485286486049398741,1071090330323869964884533498210067693819500767301882103505355422840327950306011511532654314979762590780836714487774,572763808951891156921604470799704033,20721706229928632769135362788909023146341698472265555938,2415140153840281348648739536257307215911601737670629,1037271317131926766402924972145259943241855383591532639290278685076706541976544825700969033521162814913700184563686,8524180129313305570764674691351277886560858323057356572398368513739454551261037189820834285311162802981653866556268519,6384875891277244157182580867355205460074191937870915492876221634796238544150504,2415508027308760672502751156978991743322688485695465,8580824120582029775240163849737430999827334497307045775162865591906990049780627006113311453294221388220041251344457706,45036969968687645466135202270800918076688414924191263317182702356542111270982517765771233773136548686646491867631516173574123,45780657933576675139956106992337785496495370192526079688877932251225817786123368029824571634881228382100031981159667451666412,368943106131682348102526690450667675184644561333142342427975968806586748474615193894009791807777329775482845621346684750629281773,379096925812300566582428109582051038356408857263473701956188174302001621428004936165884698080131356550741846638051043534182653934,370973870067805991798506974276944347818997420519208614333618409905669723065293142348384773062248135130534645824687556507339956207,373681555315970850059814019378646577998134566100630310207808331371113689186197073620884748068209208937270379429142052182954188784,375712319252094493755794303204923250632487425286696582113450772470196663776875022075259729322680014292322179632482923939664863217,45284865956983988690742170511313207216624066680302868774414445654770013442696134520455679727051441918464338572140899932938226,724962820113748822976709962755542575179074516482787512755274231929116925939,44706441984292521166659244616784532556774212582709122707540377958904908375364362092858639167916691044222696261619004494422004,45615393941379112990218128165329592736538269021785009384056770052407216338314290193368274332271299560888134178153411612090357,46359081906268142664039032886866460156345224290119825755751999947090922853455140457421612194015979256341674291681562890182646,786912895322540923532724331375341155656893616752343699556657071660380299255,6364974125912620489427003964512170121621910734460378810366526199470328840822776,69610099752657686901764027911777244953383024276358147336258463258979375942868660216868743349594266432479675055160474836985,69821924937819160171617177682594808425904733530076787868898735738464008350443410743378301587110584690725553137496897986554,720103990685608266094947661934727185804271438109269394694627869171684319227,70980021319674951453303596508141286173655330663669458345981891242018588040748623553082053097307920031886465357077574426620,1692130056373567097522306620428134207340068395656468731780407405994868211860682832645754597520542886707070599444112613622168559045272816167526399]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 30266930366984054321355497973557839064507722192092310190082062119400811576652942473326847257871479822577463100347664891663465501395161384276728482783869896920425922312255935262517331614566318860576312616145589697881652261109587568674498722955180354150577785261593299099980630916266521965252572472617847565194808541054549945575656278189732527468411309450901328631342289398326249901077961318940561911978361247471714950463745229156100105303913442814526656807310200972072775456921434412277539459095319983317911387884739167806974451789722215770085445774116675944254991367567709240983395932375453533589941309172238705529414381206754457190452765973878848899911435872663230739522682627069681299637483034066801319407786391039643446258959995696839885054505163595032528795721721282811013857937107421500788606824661994577104755635546028584820061311952476037704220248560078267404197564122908303705719249008830859264181134115487373706723071544695802478499014187704818119511021477881755569827177398057242873012392361236540480314932345483980992490557066130294738367836967055782723277755222043698288536505956461405470170513156469252084436439459845539418725868086490049355243868756719367493282281427993985090074127018127627318719813900974193536860268595591403597175799846416378508698930868219485440351943056893439702860623156244753302751293666825589044970147342168117301055729602897197353625317511503246635887907799228389687320312259390033619686823907557259024447753588463876025190199268755026425064528010320244290583550855169604069690995793592613944387494738306483972895937580404961047088966292739049135840075742834859940138940445113083946650789462367264734974691837190319484720121412286219037604462306323729215186491998292344921284041558359602617058789812955884822388309870466515679374572310358157481840604233195911327230808112770982115736062668738977787814587988283317953293404259222871250529571013435748905077363435308800471075032811113936094674201613607558383575443245712755422489904933609739792815812674727174279159589885823217840012716833868859506995551422901747815962919242501598918674796824779774915417632842746001825857185577065611178033886947230748409671070194295752484629955335229021991252470276701488249708371011823310008367674665897553467430519124052008064400545375262617713659687799665497636130162950065887935371090892575581788923633671067084938470530335237986883907728533078011611720856129143461620137626650981760619298896413710858261034827453885133268867132437669789063369170360705159975368577848726795419962298399058699674219949788662227136239885522640728950264437995550367885654441822253764850104970885301611505660821053816646684115548332704392505429342990715103958578766013353538351979174118984922380367243901275397184808280267602754157036241625762581448446130334765895645069837158959226818602102021773474899909056693876401994422896715342501162731132286207034373644460251786468934044105328947323853569570445561448285417064602123743048800144508)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3072287947094918135392101450271995600600652824236792047541592624983428657154334549038501555572196742003556841386874995408099719880753,1392043343244583918341929187084212201136545719732769577713578653582005657873696307459282003001061429922017470514483994759733146918976,48310539389355375413627436645814471537036364001122418433794532938194734710639403073,169752217435575895281917389824485419583244422561949163069514,307072357441423585512915204168990433397,8262794146011989901685301366,577682816821430454071661119420919174755515257116411930245686310458066988426937935663925651377763636274026224241657227092533425,2601955246212818082423312553668544502801326389684318199317276211799463815778594138408037365271382342789427785310760733293715658057750858014906,37731153547162749709630217373240385553592237429013913322508620351734571243148878895047001035373435827794634449087,33055330534364389756962688571112019411882916051447253494620277813217315694318783615266818096462802314162195386765357271327041,4732377635401158279755047890295896339712577079844090933986855499384740989075425687380654453217111842255904893772930182824564203973,25962752089563983969351706162405830,6325002634486477266191311031389881421670810940252790861986029695062260140057036,306806253586194191758377728102116580094192820687,3500070303526793351206556110220001256718932843425468470300898703478789822198352511224095185,577682816821430454071661119420885783656320505203172400712185766735266827045992280827706958112952637271660140477713776386351585,38145469748706437361849933033814251249592939621301453160383190403718111113351128121138835021272569173919559476187701512886378226098658,432323630099197057748583805749759990707208900338433500530143582925772833609848916632694678539261033027499906906768453580238293714294772120825630752866696341537648236003984515583]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 11011774890548387222577998080819491163205543294442568165388832563506109644401278245842779743309545432017300682589117475477183092074692164500869730037920057039352235667255777097768009874926656221433929072143517005724724892702767482901912231315422222750352882121886266014490289186014260427827281304731067173897432635873184390812428621023476888597062021131477976011706950720090881263506208984864180199642695043102519035974975387210771279441672949804950077886787961341091250283030265249965729190540883517047760325791591090739348590358854808435123190379003182483109325973838626469441842086468155971154156852922123430634553588979910485883327412639749711590697901062662024121670620538287427749740801731417627526795107058273503283987321310857198251741256340437012891837411698912659725617761242403396854329460575958180455155501670623298921619417545297809546241957933000294107331872395425768400213006371361195809950964128580611136944858435625432728397892083827094770421922910697314708378998786154778202913572022386371722970599926134024732010923581774557952727127099751272599286413395073527020180123120737216401509311459638806745666829827990205781651264207009332304223722483678752240741995792744472490380456162944928334258488260983144455868806054456690845415324085099393609002252270867419302170548705445611566763933894475396586528817616970615718216535779097094864165929251525386103955973473513629392235122734848085917853400753922283283648908897342753705079394677810937634887153175640752396914233954832497124365810439163041697712297828074454644200486642192502270795377519767821176798717086385733074001683506514080393366640795920119411591846869013449032769055626262485356287850172913145236156636677192642294366321674129245127765830359602682769479352830944524133159208444974771376688409427573077938566543953356123621481578916434814588062315854964998917917371943471766231069068623615087630681770338301306621417461991576307289357291658061838363750501580089054186988920853550848752771475040445416044950180899289491099648883701142153828026580850634061546962884419946976608070733032697833751372623403578829205348271758459170405728712629201448356904314298332683324800569546634295563324093750514005491764783144764802397374884994494802191279601688294236087382469959024948865062476020176413052016357625906909558291347628932707051846378391197403991316112063519759197321796741155782119935309456897405728508358310298612026379132369696781518268130549643943137910372565761466956748452575921071749335732888853582785586470996448790007644799887724681432429928542847619217989274474967373306225819564136299380816859388986060091774179435674906534533947539016295294935229329347993007119922850925099943907897318803938882131369579964005502435177009564236390284647049037536653369667398143560954794798326160700628264301049082404668868412408)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2532094851959901102388319592021168321774276880323790381092336492263055153345014553908314775404131824190515897874497250005,27720473603562755297536824477955934336972886215955597293579110169660466137,15812140479345476543011471479855029275685439821919485803023261771768750388667238600762139939821367538590683,37731153547162749709630217373240385551780335521414537088690119762992782802650896518689886999952236931342129013725,8248601466068532262733027169972839131824968782002179283548809064103750097616707738309631456925711031261324776587764709,30505982130226771147741041924940774,37731153547165210700520990933238028485250370760296539926249878048844596629913323108181276173382629664962119836647,21455393740753182528496063625128273712141279644143962434061681422093361118345290573060435121917428065584051640313964453522798404760660338876195839]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 8853377430986430031445214441630257661078632043761035762900320878197532300931274319623396338151355735340588192052092447456045815946701174350243380758131312367424308549551486660202417688524905719814549669143528606557749637421177742289217689248220770434740893455319081687383434294169702250353285019903725787255805470048092088980939836809914098453413363011969230174329783087877970325885448839830743594631012140287384762610308871138128731807023177125066401273509402356444364166318821088494484470234782772670071603425296298573762395446747572055733244067147234029310868662177323630335953680027074613992234452725044370651184433386005241342095790250641827089362651829162297452492967407278933182577483262521897753573396237224184614503708384797721497688693330605141440668539847454281599157375612195704041002959968864760895341532127967649636797051555009505594931475791801419509777309590110787035764024212167873942776492622029912252288626490597086932618347336060423935084926589027089106278324849220209957428134656264182875736621180731444731974994960317024805837882049174807361308639582561315958492118336308896005484458188694043664142423347700054900550962869402572175431379984152714472872141210746813615258112333153030616203162335495198480462769410344782808214548912449128965574343863471681948461737070549242222133704751708398866999577598203636223822211653249289540946557358395436941052246553330253621579990315586545816147010982143250769819613699855745423588150290328454408126874568947521268564688526488756975671012282938754641488201768186663630863139224157564593054494279695007915134894014521258786159055576174617336674676037319936101079438904729524906175864642072399111434326311786562243262684771795515110468916389905341914751275086318346939855046271390702064449048334400708397388896223252084191492504741127137130961824153142076885034274235149030195489597208457324546662243209936054536630610815699357579929968314159986179398087618359059617560931422927723893284095464008846747193081645654277528011857991970956941879515448092024065230131794765077770381116236496131648009459136808610068030168182509863132301883814567393692761635840122429293540508355066351892231903056288366923314675548412466789303048905879523984504707414445784981311795494311463320515443735981901843618516357867742923310822889039431223261732472375437113779440703334187281350594733393403039045411636829652520103532064463012899793770405508285796268453514807904735146960056543273934273266689534146910569202089066250973507545006981463205921861345114655155363759040651671728761026671226333641394703106114595538528496731558291357524504451169015963189257339471593017799878050344544033767566375190109177948919994093499949090986820259017571508026911510224533928315587586101514802114349072740170474013927456751187469253973014216740)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [27585315107403574456169878897959953,34401264525766285732600836907082882,3169280052007283877461758485696,4605853704487640345413844894194383001926310488451914213725425904975108326402127017879098552330457803655324868,3644646609242095474844290688199,69610100987427435220934585806950563521344859789397114947842670316243637656533289471276496590698598982443176512244336927952,35536663516926800193920150494356690,124841914354396696348529669251761582795922216964399313492609676129695848207273993728795862,720103990685608266070355894628499549260548935766379560620439814875562222807,2341312180540010392155246969108659447473369,1038482426398829167846618,294727508881296651633551658858110433758533493979,744593651399047196331889463873907635030434517778503728252259863039431517404,34400878286054996355003299541558493,362235157135993127840170233060392805598,15239647180803972224044528590227077340390615872314892894292236199114226061940472521951,4437086614293658086721343988960,69691383182590831029883487757537,3169281252668782003083959248098,291121621600943313329644225852143150307,3010969265553798073040597634536501246469349,30506536734620435123429530490545382,36348613582981044359705234965570791,29856974733472189069246165207655656,3022381925430741803045428183974110507350717172522347141437985793221276959116083711967053991829536873804326102438078392817776601441514,673534864514805049275773363508446775258579705183184107,1393962083348150193603015755314243567002860,1017130215942058372640512193971573237117701234921080338028516134210547662397151765442634680810218825129199375852782,126764632968600560879,69017936546041208619382311560432,364893450630520635944731459762251277556,744508565767859699647316958663738747804138559434863881553682554827038631159,2967429076082324593615475382930757362558201,3010985219048204716938787332682023693624570,2836708798854504455778662081455089221182715,4912455596463262281318677259517,421299992245060050651767109216814240072523894793119878108567938303,6277775275733387951613925712262623883314972777609144673537,202839611036585442331838146138456025977943282665242778903058472276669627792875640386530740672056739160847421035078246892455941557908536403208,8497326630018140512409253404728030423335763792189242966998151937691242505830996632731481668707978286512128316158354704,39149222196315193482619665715556693320508891744086311814710493782156595586170817468445857765143696750988405545183966913842642642117906,4912451969686253803995791795477,8533844848983805534306936087,8691662554417304413943787615131441173526037789902452429901506898335179024079367493953863649251309322426107576176452894,40242836246231619959664596085024039,41524357311828503497881665786438613883130658471508303560895097418179847467,2532110859325752002903766114712466176798891889226075326627041689537735469135714577969311562340262888581467350010356147503,536268514481856377415954998996641072,216635562774215914459966532167959140527470983361862589635963166916197576355664643815061033191563098990039155807184347446265357638,4671454717468771147471214629912584020239287080752941156659923601346626540496534346495169229840410384488845093052421666856891426122,4333296491816152623456018421842570224977,48984912517073504935774314381288094962991492750223682598588145900163489254848177492,19778852790949178232253936828744021639312806522118055255,20908427133701589586433119380430516881996449580661486437036895964929086969248542474346340017555075101887492562806780459066719,779403795321929218406076766034570919120605171369155041837709003750876751200,35988370805846128430336235975744103204922721,94907467402103561990840136444486208182202579567204854986660482266111841381918616254322096723602210815151487921899575349590559246653847610731,1041729053478947349439857,1071212344503995058148289991483385021116933070062862416758527795663238728724055191535257410814111156860478979941746,5659067615511247883792459957979897295414043927203599313284765128141461428198667867225335045634461337220103908855019316597,1393966071032206892333433952576040139662719,766335836433808604888663175645287968881095190911395202,93546855033423901963948141558262655476187488593284,11010178381725551038460144660317675635588444486701069477253,130748331338363032822812066864362820363217894518926150300573682284248355363365648083516848155601307158385370515,1631361387635002802742304345586505555779840617553241492,181246631905597228484180724154094885702326861014421,2967432401262328468137103725624361966478742,8358188295563726065654300887068028526127979206440527574764398575323079450879769786087534993088142111241797735683302807,1020405772371180886312194071136026420702849138306731332608047273054760998022260605841453273577600709077624357496216,4580753954937698610842786014574080406722037788522349576835599756537034580910764654044478810833482444470534453915486417429710611868,309095563882538086292163918429044457715579335044449134721789243189970790501617653187126859931200200715008662336284061,45036969968687645466124001359705776564374917002224934461278800783458052194533293594598919519690888228321599176842739187819934,1017130215942058372640487745561028416874497309655325465913076046396504436518805391900012321375977461133615703369119,45698025937477894065075916667738547604203321685189215680563449578732457985769604940424108730130603513169190388867762546124192,374358228631133698299563680831444314885305307879084578689321017612055281639913176047619125606567619868835825192992322518744409505,368942858134803981776949590628039854527031016716241186940941174681167349398105313502619175594645472255364357984083331167515944354,1027320322086601321428830931290586126912135780671195346617385295292008983681390222088093552872407665283482192553379,8332330728997342189765135127773305355514946118816366502079467806493716845025078140718235295048059701279798093909435812,45367497953082769765599959013722162084289119343707075070921125181095255090151449267511514124910745870745394782855250866972069,4700810827069571780792664862034739447494899827769298840363324675287631476748526736445396131047725696724390762752952608168,68477996388829160857570007708474600745225113649015879313233396910604363624669886253101556756563751598520090081354169034153,4626633635499628728261146727772244014688013851873931109791032442158668457923440467175106945395160291219294363836295013292686026154,8358188295563726065654100638283410940837400164527797094745559505425300905523569754043764948618822852066973622047188395,2967432401262328458466435182585465026749869,367550689291269701597495466811256317359,30506001939687760614737651921855921,3451289536471875285792966622995159683392051388035591828383175009379778,40242836246231324685605836648916420,2003697564794524332503186491130106107831749,36348613619257083251618719209006534,281816538684263403611384436740825818567,1419778165224896153722196563547129772286450577472225178550450317217840691809146772063537040452128349860288130941727810719104005940682,40891863462119040783928672781084108,199141017445507029897238922444313682776517848245710,11010205320123730321662732990636512262117062784849701610959,2706087566719680980634855198963308071855568,1393966070301990581850524387554148811548116,372202663164069242732033835730715387349,329669314529127012267150881179784619478,2532094851959662524770999973233178283610418018435904092741760505468845443870376168140699105129741622579620450303737963992,8497326629963096545625491688449370721848513705610125407258113190721540373685710483705358033314297841237485299681043938,69610103450203569577107657271730027004107979620966577530606199896443322554825147205602232837291009567405745322505667716587,69610107143991307067814702255160923861242931444049037708571865852372582779262071715092375301239865106673111689122013095405,112491940957224730453653995305130735501841327051984960610215410,1037271317134167058792174278375167324444398645704361011628163026644219785143229709520447118506584846505047446627827,24309206231140994731761874490338382261711119861,11247091950312511912858591942907414856668004904467965088403503621625,169496123933995178721324158484800251389,37484250253795317373405635171952127]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1902882637861323670325836809982620500789435160626510890668153164134699139663695597631848901676911845337383414256081204334237336564976073101873791052891344550865320801373672966165981544643374943423387927181836723135301782283404293238566237388157796481060311306926396706665833590770413038782319046940371902799384825476836752146536946909648341309597354434363906781547392431853568689663512710707734682618331696204280604245837117925485039752301005105236423129947433235308826616044716463284361740547299316935195747977197832304353104477448758940872337196077457098925079949290094955254424593363614912377061661841934420132924786995616388053960987044207056746556717702365733006357145467048247199214461207548288365786504230380680803366705971241021609554402522767487686484523228100774875501049908969916620766751564864159802002236406809165293746955094759245983102564758988870695716078462990364249411985998935718165217390182137698839146835759883008567311025921970772413586717734176217048145781115331588911974308804319570539799976671740923958655819072586954139547604739672712636395671732188699984710509986872895586594802040059739871334162651210403124859360363507338797419298240007531001914623815231325104319538169957298709499623628017125482706590750659902625586571263599330237510067503398002556971532676417888915825343982053058402022408803498725800905743438560109936711167041915179060396638251197084159416007512914742472061192776978546632588295044800425393888026990568627711447055964216378249888000834054161761104588427593253526737373306961857287340015624443632048485809471864434400307646342522676506949110193244958054196005708215049834243952868974171227160203835715816569713064198308486873734945255707755730409107822480547947684445563569993325049818642256160997935384223451458463148684886802350182423898952128906818791050261586421563000757154019119953738526784869060391306477139244699896590464743576403630096641812351097175917247990967157145618863134240659880349724188542821994832210224090424843192976580973644907969360463002797176476752419313183409998737941847088408227608350455321858392918184214296253613045578484164084120812038415073591796996054147422165722574155047988086247497725507002748953530200030295641617153821141239584795341312085673069690120823742436971433151231871741629558447650423878205913865736000720710221062264879592278945887617158912276121120591723414722377777212980627138541957070269899013171917902474078620894812077293768239132158966812139521481706442276708950464221424051971633785232759685903809536292823371680821085647266412160383519078981909347122656592915813459402787675088357508507490328766259017620221634029040579308418814877651098367848009705383447673638215344172909151813456034256018104436245758836847045967799855150333313325669425904255837687630930007353869752195365825250490421887556384838120662476411512939868424915891760530048406351245302831289326178055371000565176650248289499656142199210130251237352144790620302474899848131457852947134594552294665154137469031028315565976156487906695871329184497303074044879300885052975570390233922931492382229246531801322766797917055248488881288838525237998362363259580464358318949928135818706370475790330892123090078130104641892254828876967124883548044304772202297450802663175135136128524922145213304)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [313496024868202528369443055187125652177778334990539452932012032308281860960509294957748524114817334515631012691439407870874269155216958980,1037271317167763229924841341533528958652925309876185694086682769667719621657686587588149532687298008904121553364503,93547390332982419612670688378171710177963742701082,3451289536471875294773164950265154197194432654619684434199769626289700,249905005610832218566351839765571741222,8416059992164680461646011215131394804773499463949477437240565793397914216597677214539482135240466143495078847480702557,766329989535098814212193932114700712019573490737587807,6183169650506246366938868555661725201682712973468553575231302803114620666521313,4580756929689558166961481298192966554191717016343422916102190965171556346387964466505668581125557814421729501427359626445839247075,205818786668566156408583747098980956935422729862996270803570611133202719033294091903522510382768667053590418260094960491644150237780919822063,2568173472793169947015235990379943750637327698307871710482485082558986930759776979131955933736631195515004454497996722006033409728384598124276,68944363455813062337320533061268227618381884343905885957306244144002682684264933652960290184364968965822521928754797848500,36348613619248818894087720539269046,8497326630330056324183903130307102065096847616137575833499218246746654425975422483139102123287956351628631633769375676,38268557046082466071815568371305889668574927851826672385047795879938132844313486096834756538862346798093785163932193397959688368269297,94748366406333967877714551851642183265446692355815109837075774471635758260194726166628112810931123500145331901489504257000236959823692479120756522850938079258618,94748366406333967877709713695079141022141341465032949347515924794954493364605232854613993974401919148318879707667443208215944998630750891639084015954678606047231]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 440458147141628695174458576933293575456565059393715795657156682392753157046648508704116651496454102321437930299464415636257022071792343850986810037747129678072100467929396097483852307663566750727045577324310780447327999052742790342187339255550589924936601638217837697838769982378731327964988130627011141275929646445958699986639153417249751636073616970253116356182353537764703494837749456722172276497907777008256504007260709485296651828760214221935819768051403608499716863620205085447001618187390935997349064451898737100764929771938104409035916772421698763565285877362104583133551342984740642330579283172090005106327261085157762198801658562408234716533563040671781704211072587258423069500941834293733484675684479547391983677271338636491506789494262156903042546985625412851262850075510986079365135670078896634119667676251647557102383914436753588512926570820392477590754190655150678882892866137597837264937696789891315366495562882497284013053486482145935252313291761810324321912489707779365846899066118303344919018201817575858168585022149482259537244471599609169517642355514924713068578499266628672419127464282244516484263717188113882776497928356310708742805364570203004877870932619033532572069436168128460670059261202895765352127851465192763625946773802913682199276397642398959272505776012132202689498258351301989727509715288569145163029417973169068900361719769232604498037291727914706518455039706091582491517459865261420399986593209470980470219309996608087958180301813525395989314612663295189283968408142595944930502988704765429909072203186131671556158362487970097023071985230934891611815405967079618179433118996223715182250274719428864854499491796137207479211256812355378849331999579555993352616107668627672891312062649487512395425875054916519328889674829161819046333954211788423811044970062238121963639404112085540900827876202290952856417028356213090736094816983774196854318688076999367107613661040897127832433251499935859552898298003947220608805160927856719213087215527108732308751387968839284476408433956806874900698539955415818173557185148762493963546167837368070481056178517742006550744101406083062497329843063326794335048676178311347645191584910542433178160201613620383979574697780616423078972128177912930038383038015084638614538447004960486787249804356743212350341519661187452933911793912928722087831317009026032204277909366286395657920054635079830563227998298407673852459539605686508516596761323018356231664545391062587218113811810820664321715605496308576035501741787508363992039200066327094999862995028366400525571753588434430528555172177427963667648354947703485294295228443101918689799352734315896652113615539344521999326601168170184085508454872078349902060191096791882199553368281206561602582167156036796385629292873205217977083663217168802122773334924984535491796578376872339278124751477196555713028507572290326181465218)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [8416059992164680461098697883455594191697007366199448969394119172081626255675170716154194261731054128373575034918250631,4671475706086573543007114046359754968201185352126013722966883697340667021910556404207122865752376321329193469023559680025467922582,362233777308130038105880238570134939800,69618122989626482409437805002287089495782466806722220515129395549783816107746535750741891581707455985355682663930857105565,38803199170247925010986973952662101699307684,40891873370475058345429379814434982,38268636246041238886114868220616229660732381631067116430186974205919750475274275311500997722348158412359241525706610268080838157641899,36348613544294089948449396315564204,7988605723606300655203002542,25962752079892577304348280902133936,212686864563100137416446630164515629233,129500668091264433920495780297318485067424563164818605369260433955621869318773512347926758062709398784899655859,42188659967862248089618601730746548,48310539389355766336145119444733906293065064150881887182354131507762870439685236917,2532094851959662551650944749672092730624650658944103062417531776615024740824113780992436284962508336922685070445998352572,183437992320896606463027765201249770146413596059850,20743132870912616713168175699296304185755311091383843812254943493129907688652861269362493717636795274519615470308397877930228,1502724033092785000144879726886449908735109491718203640,174774800455961857524053630026231786620583162635799045253422,20743132870912616713159211525373498027205911397306825131679419434828899912000965905040490650658146249713016744332754541455715,20743132870912616713159211525340106930497593518653790165207424521731166306139541359195143265120105357532756676566126065461681,20743132870912616713159214806483208783777647496322121307223762227117717058952379440409357941443200331284159139761281554295272,38313316854760593581482678023826668883716590,440734063929411998064538169257709194123496710314758662566537248412423814487390881236777953815331289796390839619157344650340894865476627267320330247831773417060480543693211806207]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 286183981224857314868227324497549894595405334047952334934183747920192033869979948212573845183550121867179319527964879109310111722098534691098714859666103861826835206154233872014902835676861186011703679779846028564948461628218764422631299777721823810537677701739214127930488831770807414620667194163280315127138766697264943239589363123386219126350901245761381816695702889896264933090522389853903673115393602671026979351267498347207034199344663419937537464407944087679277979567656208123301166244657036310931657744910274210859939188797379256769715383258056182388162999791504564515524235547051460397129099698995365380131731997261394560652046298874124927237662042691578557217428026118194836395783965758622819840903711421215346317732034035901569349583948978602603147173710102638733460361348711830333721458885950470991843289733853440819579721866148839987716426394055880503444080709149883898203856908382094054627303353195212168029696944417891998566617200959724974419747905841259059535664416016087347056251479784807835920836373966827824980920773162697109624347342707275973344594184345697557424725847350554395180338315873089159055265973815908505802270613158459274568726972604336858852285588271933755403632714819470409850640657871880257938376761895683797326414330965739973672847156688230363958298593704324442542470994353414485889026823945237817674428095015828038431307314392251673702693642547898024352375205636332443318567863304434536394078644663257004121688731392522592887321814744812965141180730026131069842815425151062678396129358709545537093317443269868500303675222462390982257911203463539494212385441153931190568715416568527811287304802037867021333890390478295236229168961385453535529499069758425222184910527218428968233720609735176670560245833718326513648974026659370394468753374262556286644109361930035390793847750786156195757688831737346984356336802899875497526702490074139269172380087639231224865611081774407082354062587702397405954084079557951030394260460071157009247154162108807120891618288363437985443032571073041519204692895731395614249769693809088016409251721162628760644694027692209066115368295817744095124831812634957699996046358857118122251762960526123445179422954343600157408246314254648085396137799425796309054041366509863108859056247472557768641989544320901176318154736396511024753118114750301688634114724256406275896606009199464441599848981591953921197642806719719561705015920783534626882782555955432729504723017205718471189889584943967219316276159703792051884918478438995141110316289294958670898732491232757251890862473318776413479849163097050189492789078174567615923956091805273153660393927198543005756406827577537054438795046472717025688649214578288704729817137290591251654133237135462301921125012728805821565647894072879390212456764229037887513457422201564374164883690107174828833132949636950185121956953)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [309096766574868808882820777972640200413727663735356772136660080003252467706782622924333234730668240791595921837238837,98211658661750435995386354572588962652072915937889301177316089655888158857330716630760362687912310340951696552506187166657643538531302178144981421763216,173312681677662673514180423491270094154046395526192656882211441235478569595166360471648828321519393917268928824691199827016526497,15239491554426785917189675494914038268458510045287092631018136696543628547956775430858,24665887468602943447484620263604294301300075302,36348613544293647100473243922869067,3010978572746194295286003095155909569456973,309096766336340466494576316463927149988078998921088337269625234632936624835926320414623766196657322105850861243706297,4362539507723420772659902177168737807290,309096766336340466494576332762204617897080313044806410184461935977362783983239538129839515555304263669695912687545275,38803245693227757678422257218138090881067964,38803245693227757678422256947869334532697021,298652467260156622977315474555640023863689063379,25962752089563983807204523095141333,200602429868966107324317363068857245199511615286232,1466463495319944409953612667976755886575089635220699787377497426003100119355276179376317796841844805663681753188368554316652912854186686962314210,1414231471745962962198852311586524243094580277073256576418628523829513868050688678795637217983380670326663091074164650750114808310758,3331085366286376418283725014454478904598225054526109167132926283584929829971710267627777003,440732863748345961123183336260591050329169811322442762128815835145908827301680788514289593956797116050241252910362523599337972453483702093003526284112976435518471277673000840179,304228847769451705088513545191434475475660071135851652051279847391560076283066300147137941948053032521507917484550459776899083314932067327]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 8980791796561864061254787298236900151190944237287173360753815544660643741109888411860413293455966780005569233470516333385935490094975297982406058831497840829344986973757703616842798258067290805194339020504874675318377393538524606870573166853587373581798601801685574223436093149790749499870148994257614473130066782023218115729053285416835790527055942578995458306821034584684068593941968821238322835158329848912928193816730928346114867370402344529844402616001370590887994642347957772080730532300818062849879666477138993099723928843928233939405697499932963099139958668178586427210943622625817715240354395119773129344806945763453371812283792682265046398454319469419369273629265841530881220052153164147205354284306432397633495058329416352448374392734521203392717227789147079576806568118130112656452309952901098044409275056774551454741426797303580057759279105033794634264091323882831050142973840484662376663544882234555693990850080840495556586880537484770517206406892455361077246636758582883446359324740661396992817183251528717436664902644034666462531991363000782621617803005024119013628774262053493270398777733061016023495270805421980570487625441667908028227402504344621472332394143084984082093429108485572879203843647584784874837677918533093265063683775173502128472108134833359573817797873713957044012681220373958514180734529254133642099796471517512880033522714866903182985986222545308645608635890205206505398427489093603579166476819025532298252532184740142853365740714707011622996034244838880594562815384023049609871668180194207185151090961177192759356548289827194212448927719724168311928202883335649983663204500352794248390927942175647965491129203694583749401660837100994592661963070108410347743113587638443096520726042658478458001707986068134045042114157385688160526237170013701506800379054857229216654191399398713986043597474738261556435050727164566096422605218023184911037810697598877990779134531181111326535735768832080935553067311318464375509184559123046851106938510072049629883742742005627714072128006450009124485937149793377582515066950584939595210067992091649816263783219547140648639113003759651424234237553182431217278478702334313947492901095545620292561101099839523815942075420816437327353945898973312879158001946595891733882439012126922685590427453143244399323812426325366859985661691540254217386811843105825029781208114791265737416680776254212732041294194284504250632899988667572003334135031280447040231323935909363754284482477629002659547655631041888515677640991187023965837272244362731440730889276362988426381259844884423536808009080769807819920489666897859992493918677682512991628721977511235306822581499362312830917544573000581463578904150546780410133741905708652789566548468543811355654722019023218108259191347610469250041096004262179895750707679367758984781990899262921561601196536031818045680)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2532120709827301101523569184472491212823782218718034878434641556879401952503407618472681577155548231528978896618531171665,2532120709827301146323659015514613839339007202414150507446220752134553659188537511827368743555280721469863876612690390506,2532120709827301101523569184472491212823782220529936651237572250894239607254110630066865900112929793557462980984733543934,181242974567044467032186715401290304772368288722431]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 148997052696699862590680326245600507969797826010539940941734375002492348632428038677513084049803637229415741879015799873329834631462539435276268938833176241318207425322274814333865806275808490637336252622555933972145395904046314944515066474043056407851327872617597919578220147235799032047391157831273113701588511751503263458897408629462261697833086094182406195126278949188188423338897654702524155326918028614307861276597171656026378475371052642604315278812606338195678034973945719870145364115726474477368404415990362927923057645414353137115680057018496451186889423827221649180352893166730809600821907544688029033593265213325965063696864146715472497413800142212214141498398901010911039187630151827243862586188360034581553693083623099147538625488341705834723694106973053218962233759084686211193620447615792679864008292936807456311790971478058009733111855889346224960829362349902047095735592728281531601269345913071665261966041588892279383016032409360729635617668833383794348494683819316688441663847891255592030227323230892261804928903018745811349983721598032990373393931998924222724905000636105918847534265180071974664707252435273699708168124386147968479310795696916943360987337990857954746409093648734713396390284546746170220526641447430127572582210437229522767441173233113536663750320012838551571432229282072744142329459560528411216219068126376040932065454802592818606630683384150660424736728116093830313286251037979856142368888702351093530675970264552729576446697546272217392954890377195728474142298363194741302665631948080937514009201502678472425662129695448996273489357437741539704949390389466092522073779125569193984369424191671832457120568983061871758932352660345111108351459308054337949884140245928153864611320038781547208994337610794148251842761488298589790561846375733368326272533243951507659095320363619283562635871866439045931481945628457373445965581893816363551873734699671240795042727358854453132360825399445402072939898583175778549894520480977815698474263560822732633411100486544281234105014699095081377099663061445800408624254764017493190429632240220095432137928903519177878703366766185774795933064685762277823326307583934313973314167739223391790542465158619629077652319906542941093359750246203596580134316007798798871946861767982361006900238824233837486377578867229286812453527198916881191022726861560016552873515037765861418631213471427174094814909481689665164172935584930218544761979003560390069797672761752040392573837920727832917034004941073881116008344025716948036492154349876423311049146426587700526847297025884435205952086874829233026621870782662320534851435955505282290241546530569599646333928998050354956994506905303486311377773531426919882942345569074874290147898118156109)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [37731538859416560851388710505850482176279174672974539125821332772307466497263265536756540603561008657959609282247,679722338041351929161055792186177600917054350225907101621328559347859616993337721176028424891022758399314099813068680,45615393941379112990231566633782659564288351274309546326315243658224695102451391284505713557756892429923025956675193455882195,1860289489543388729520584209222584127169647004003597910706977901754339269026099161,3061197268318434866100881079931078103645446808386309897756372958321642232558014793837280130039827946035197027523996235640399636574205,24621416663920423584503645741238020301691662335]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 17591467719042493029911041523588179432271875253090936780089232437070651922397309828061265592350917110079485355128646241929241377242771943257376595955852346206318640756525094295416176048671212678493712811110840747666231974033394785520822603791699450464767246236561048082754374971553509704246482379781579687893165714524025832273415301145767935698860596506232660517150397550345791295974444240642418805456491417077406855233063425230382974540954126590122409223140354072348045065669779270255846814479619777398389837791638420781107131810465733671278302557788214820686529853010083191670096972936172356995424005542531015764280945569994204493865525882381859741027446390258749872446831822515182858774378685599388015357743117499789641875249685573424097797019158079559089168857945859178727541027157482606221050696824118347184038453541030407322828316590674674046583544468550590647556197152533527377663314197223873341249514064159425579519128563354255507508487308515451342835077245373518592569917266568320470959062510654550409633784382171245330185299123764006662809255432063470641203342810582492281636101218822947528359331881158005795107692281319182105410869268557050799412946567476215713611803480952654215759181345442684559458379163127590669169885780091959213255518018770271573588181692543885321490466782678732355952653927818079654478069258423692464013192225240756464636100953870200085257806172782313252126783407830162010470030423622753245710662259980227734954908558324204979668763284063083712439525823616760287715683667764656837313093673535780180726321981245530097220661179005298977744801293690113113500759109011526169867541814167801504286678933096528203057500088565331774125893523015350110714381935987172578359917991092362143367011617772180681954176894483983208909029474793183728625480607778352465535019372866297897470944098655074028264087622971800883011247965401700292983318364352828234608253050685396082528538409746331381063233347463412429645954609774563352672965533346309967042551135919830683183958341446452786217102953182477864282009817882827145916990491843394539515748588100245553583412806238725471648173574978119948358910982016507049039247449461651067929780030777647163615740627773514787297285060799477864668523857227743430769500302802479164781661630843391057915324062779753882410341938118100974244562026138024362509338848847194236547809009894561610757959009833951258909210956575721823919375949935431456999003273487281463280801071927281251801907208506767073458638709227247033805579506649099933506182139504281007332620489901464766847808513698376016846807427032243194759663866983913545562884014191333145323201891672170096483419781551048750291654778319156438738970529629679665896569494502655375602471188142145345460873328536620778893728839212237065276)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3005544026357473582090368649492814261760138,8589247504806682855256207509,38313243082525698008399644209923057177964697,1774680563076375090374568604725634864821215869863300817199459002293864430378366957683923497031589698984350254510244366593180888576154,4412870776117705004920669784383609813997651307479328859914389191894159518486814735645195049192126398855408698090023298202410791067,312791306084509859617404570710813681027760363173381995339463008777751274352879068420910380479150302298313173583900829,4605853704487640288372858728059418602789324871028761526380307746206003971221624591073573953358855471083139498,570911791224741243513593725497487788,4763516263893156698679374551443796949449259953839530475218157512109413278387007201623821182555565677122976906525917876784197644721,24309206231140994810961018652428933074285670834,5578374773054000915233326828815567270404271261437531701270401268970415277446663932675909153572768264013090985856544649657,300278359126654962986677759574413013962722483343824294248203961269408537419746602942880845969997769026495946942127350402691092836580962749,40242836246230734317731287372575166,4605889540951162261783233163209794071852595141506710617810016918054789468164014198378264687524448225024127432,121244073073700176478696825074230972080556929203812793323805114133828946964854967038874691271512946313303011786,5706786794584334009790111652493040350989171309471463434400338760873320159021456347539436640037254727427273163,5890266683863539730718977324117207306252896508604925924299345868024273989108535132185038124286064782351643084,6037050595286904307462069861416540870463876667911695916218551553745037053178198159901519311685112826291139021,6110442550998586595833616130066207652569366747565080912178154396605418585213029673759759905384636848260886990,6257226462421951172576708667365541216780346906871850904097360082326181649282692701476241092783684892200382927,6770970152403727191177532547913208691518777464445545875814579982348852373526513298483925248680353045988618704,6917754063827091767920625085212542255729757623752315867733785668069615437596176326200406436079401089928114641,40891843652658051479112226904388051,671103149185890636833369752164270881825533255949494235848398084305588487221396125344739158558006962571334000777998806,169926009055261125860753668347709001722564972693094406894522918028541498386415496173054706118075080493048194783172842358556439002,313497427842452608028573386078925988428528315752430158922416452550638919115156018833945037450274579954756137855807846296573754696894886365,2532094851959662524770999973233178283610418027482603221032152547620512171452231497695143903061284979941736893792238285278,8497327081323677926893024569302981812024899856075021671216577111177596492057050150500356321051330714432016258043064800,1037271317149845271987418907849069420408377755651212530108805573388519708849976252618708245124250988957948696441313,2532094851959662524770999973233178283610432857918270326074467662115072724921212938121122925568401015124613119887030727139,124546711080725879455416407163465977275303982788215118141987242062546115906422385162495517987991527301941670375,2967424424514961720574726627237316364775912,70296009876374178518617186732180286285254228501895629147637632921446616927453214077231283095678063034962760025218650059243,125354022593554384627503416118612311878464373664402353097542873334010312758805531814936164518686291543608898028,20742921027253555402924031780726196499336544540436605103667129074022596620569251077091185167638898909562321432208729310343664,169926009055261125860753668347709001722566962289582064975042736876029589329453490520663787700474678380828252652159172467977466355,37731153547162749442631837883126625252402622250204066913500656646606603271872515672652854602768392721229326430719]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 201222507535050404964818948849959199155077346721781831435222502738815960071118324314248647644760315213923771290288155111271677196206004025845982656961794171031835506407899360886816457194580864854737696136946934532936517786365720438186159696345866274808104704830985787308128254007141213665240688372284048518370402868467529744193400548756250268841676486099475181690060988611497411974366588059466640665756601918226949805094652011701891538242327404924574408009522616678481044019788514101704681552047704213683877626108358600106926300309027113769396350491560076737229213029335617730672095934161443685094247628229897923370342290436165151951929156453797458409641003433432315122633412295474427299627721664724639906585454100495616370289001462462814568605082079221604616436997244186406074454839751462213582802585484088833224148679943061632482308004515127716168319419989578764390687073801524029639380171368757956862365401621773396869035423895020984024683088173724175765758011587880161105401494448550005743777380666261896903687521462063512843702933174197579813831176180178575825183008140814252122593653314250687350045459650302037835662477694382144424862613064649185152585951618400956207315713272775135995591640441423209009117487308780807211203986368860225802658796150887454780447713195071986653425924944777909347627936509723654640819644083846781429119706618477842405314402481363036234262627817973688982310817689124599332561327811451028640572921848419975355428751911386230523128642593223846273333850892099345931233826755331953875569441294482487012805223427279151148010723913747521051364164385603195653386925383857248438875384371670048173514113010774529446112226453387519364760932863654632441063428823260150965052546960110455969400060449684056076671515208208269589495996758253423628729424447544317095451745845045715082422816870523905136466807659366933524835896441212662310071942012665578854580290838920826846086991706143371259444138452495883865010796246358136742146272784924832812069442337596312679926447828467815578288205286089947080856042864246801269392812001473981081799610302549116076005181491547040657117911903200887997018928800751596828980219496270559880013178975295020827705346189989726041943675104739145922089531554897482258333739053604351042367839051552791985111711125377494979731241437743309799605450796690380588747764030411246649577761994106540507015861118693535656306031002044947420953644024597486964228348578472285589643595734535047967387888641415284570911933006658232887511670536766365820154094149478357842808026368994784620403712675952335692869565871315165504480152298719033540997452117400546423670245471342868294909669304820925479253787149341145242126698502957363583627476584148782325336095837037534568314144949899703722499086142722778322382114188333931576424683079610507686339962163910976207770779550054749175298543132131561161343380034339142910002933164354226946475318731929899162391471647559783041877078696197863722757560574003557023811748594606319892068556091534153833661497103458)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3675080249359184429,45284876073451485238292878423293868086500675066411047458670274924295898410087159797225664107234877698183882347334327938953777,5497677000235330494176375321401199308410429440407477231102701700057516052120413150694720119074355667507239491377708511797,1037271317134167058792174278375167324444398645704361011628163026644219785143229709520447118506584846505047446630968,169926009055261125860753668347709001722564971843102655988937165477790235043619447341624666548868506239381059508918565231417995835,169926009055261125860753668347709001722567459612818474761684892258277736150293590976814585048192118844805145811656185001352999484,169926009055261125860753668347709001722564972875256680769927566929369996496065740487629807786563675386531055239691460617500209725,20742921027253555402924031780726196499336848097275118329788985573201169299212097275794010517239824265275564519306055517319742,169926009055261125860753668347709001722564972693020296335263976623487945618833471390927567180188726460470466316970015470794158655,20742921027253555402924031780726196499336848097258832968596797034401147648076516017374182393466160435785141093241134331834944,20742921027253555402924031780726196499336848097275118108919615918341244217360357601223724214131377791338322778369427899527746,8302516789248033070636819803971495045744729421798025011046248226846347379921044936825252737797023669376791938932519491,559173249695303493374410645231361371933724169054975380562206746903746029864631731444231069983277907606409760765986373168640580,8248601465830003920344816058815141458032226959452956558701260711680971256674952052058505377860560738287309715279032902,557337734059560475754606712717911268940639079541314399998779121154548047637646292727728544294149333329753565993185602258973255,20742921027253555402924031780726196499336544518197287075006971768927516912188637131815214900310911276599271825974255165747785,5497676999183054976691713106946453373963784974137598285309089979768421322098999637834730838893044704430133958837740352075,5527937738889647056973995312526617359256361280472201679106759639508781161552983523616793757783228184865245896057787888208,8304979715248758320638240413831270410642686409589795361727938445717357093654518727158346892791425769854736341269590610,8414828679471043130615844367982981046919331822913903531040484545808856324984150425435883915019224993402736971264143955,8469006437991085541719978772903690440273818691528414885562083076292335859679503566304951005558643178830966901274948181,2532094851959882756639135946298228130222530042023850158156277032142023138990604496043673805435716481479774947206938866262,8248601465830003920345149806789504100232601181594545551219167384292521037202793169074539065066743439615804301585265240,368943106131682349004568870114027161541833105247040404073114551372912464081642891675284686752996157976774682897248114853835551321,564774613708450772492815762667343349117473537690290347612758126792847048537114885438820340031276571862802289053835715336581723,2532094851959662524770999973233178283610447679305692702547477460096976276039814694283200485865060098253317810450314932831,993532060070346896366654244524489158423426451403894667852062028228682856291308553867537210573415728479775936852576,121280769051556017622882598208555805471609674243639485821784915555259137730872382795803811568362708324287885921,570245937188548575606727905704553000514914004778127756444346523448708224374245382334112585944282199805097798717274059693994594,2532094851959662524770999973233178283610455089997416133861913700463901414740110703085662186549079638909381929817952334435,20742921027253555402924031780726196499336848097275116673302401586299238585601907707567559342604998540480448818496723012924007,310497809570249757395959337389378643041228715640988164880580834247170164796670916182531231880950598843921395565853948850165648512623161961,36655073129876148592251339230371112077938518626938503996911614815975499479877111997564922362737993976449298236796372694961923878400619,553554273960586380209909491717136462569077153948198694850038240973137752210099949852457286356782075994858505255733297680593518,20559084503067157780813408409976872361810008965798332508970825502322971918390847516576653888901011403409781922377512829408466683415345136780030584,4764065518771225294229391092635809396237744067609618572878604790587567245710518756051174774204617875300669906677162509744161796731,8497326630201633840704559321025164955724556717156868372153402972797193940203050767146067270013944536087855326566658689,570245997723576787756414372190443321872902015504927095470088614861370201786941066256865556787117322886859655128171516482663087,1037271317131926766402867931159093771221271163194763217526658322906766293990489602912176588183999281277299102692064,69610099754461367605334332231326529852469987664471733551126282420495437654798132651405885136562321514183046167163576628036,1676260544810931056515026775153643837512777406735627079,564792225430020606392094291424762392771245438114541011698446211426573899113675228036461105741802390631131528193765655586124616,24264604741408547612135159996686886344465265491,570245937172540157333447592716099519746460853768540051854188366372993440999797743799606728368901256281043670582432761695548294,69610099755814128133012060170590870676220645792240126699297474666022837254400685049871899599997412137252672940109971174308,8664553383749368043566256809950236179163128943256784849332255715391012208545058578662566769085851833956755335823864741,4671455130719535094214241865804591300064274072602887502886048115291844181295322172075598068678333518548164160677538165037933376434,122858696099357186822870842984523641286877710956187263234916376676757340669621260343755984332902474796637467571,208424094676121020497857288305692800449461275594992446719159618630352028692303697801906669491819204482843678403064479510828558890506408539061,19308073390913275008034769143524825478597235980263652760265427786626067757574397019580335229606324853170577063511001117092672196512428986,20742921027253555402924031780726196499336787388864997613691603090900530044500743637373274462159199535200371909026672170611645,20742921027253555402924031780726196499336665972059233505624682143264342757901632044168460468407211145913539135224333828469696,20837240496361209063184782221136564142696322598390456228823196228145322428430387366860625756981526925841475109061365748216024036686288816468767685,11567280855885229908333753156285791278013399808455887470966785258339613082615355434694587436945973487834697428111735013942402270132033743602902679335112651737,313496019306615127810357708368495975333739492710536313873989761164469537710179823304344300533193820309538516748828674667685124315581363167,776269548718874244165438409153801086926817063432443321820308551177290002407292479139790293787598333743413373838733189811088821563809045662907767459863894173706990571,38650141651373446789424507501829091190312243959606884250325137028766476853529870080648261117476101000121763943350975038330468187616239,776267706018468391480377039608653805550590761393674748249853000421774279008701640977073552741397654803225726270270111350526641734115698529954130764652860763401204735]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 13722246488535223662127790149029611968157416154455743208385246301876345329407414391178492364901245040827760593003676220358618962963634776460190192668995019267216357684495308195887687132473663016899315255659079988813947205742326815358164333277543918222346989799911194231503676796227578109839163162251567486087689846149846987798487975216479701809073937720879571858699550054844138471547974232798111985300888978394021588007873705574152015892757087454351336212782470017578238396444150196939827463029640020847105339500440326399337150544885591074800050087076152075671489989911109751600721191011424765112622415195993928013842920573596496545885203534965694043205463246105311861277126078790098401594372492129431339911616411600067850794731248153696030028988194692540142212468066644749029965665137682092797779491858088087861728447712459117070136649001176763378859028430868196603721085750212562716410811448626996183573552333662522957756107546446662125885655036570005004069149434712346154269046187320428870278972409125646834834716715941668512439747805059766631684670044415981872980907083081070292570944412895037252793460468757685644425843260411173484507843555650993506213537048155152550833031029674012564002087499109411340411929666937067638328153615732915186436186143066694981185724742330738873007522866647720411375446580598672395013225721421044587000934565906357599867907430641104504614544990623228044066050257875517589306613242595719333698685983064048232401528957098136608856183150662390411552018233025021796808545839260418458481769096262231732994353219860332588763614974157815349766962487616634636948637825415497237482780578160596268735754715089178802223388223362607364238795557454841816813433084615762561016829776592820468617885495464481079204912956607878130435867756581463292869525439566802566084917687657190969863549925397577825022587011910335823791964618776720589875508108677829975118947150887940745965825284080359605347275658444150295092583486642188170130652019136782932389638503208633821591475565291911436691970180628767286471378849869733465188181786933090547481367127458393319804225462948335880507660003254144514051979778760997612323086837047889899123366127607147540417326883954189510475449249084771439865768592620247925961874043519932470673045609250270450933944163905853069750050842130696050203459724518780997841878718100369529899853117801792545349346262282140848286529330343544906105076635873157992094986476436582593857747635314968228116294924232097453078464300394336976281106585274228478066159418361778918893332141458506356684848493987268600196396492428114461404019449193460479382087143584266108657307092948629289652283526518785480122998826805200162320009591729895937927631302727563744575986060083316901131393496734682202565065508150829752316772192636628942926808945319278904324529858385082189025260066478666061190762290420089529845395314723617032442352539262418276807604961979310608177214472565993790292116107101901279172123697431018600719210658178271626016781343949372543185514440253736730667496385203976683500602854560308187213672732040386137193237880197842413752456427426258325400696409426766379058497066235746310526879410)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [8497326629944744070372294092055296173844653368891500274682756091410987318816134201906318056610018165247787932550542794,122895392077213027967056616118848474677930455996013955732896178098187531435638676100685104629752236807622342091,69610099755814164833476240888229193836583059518183309679642083542132464547244820688668207716792443705328911326103845582324,169926009055261125860753668347709001722564972875219616445752777855732353370317737850404792237030744609978155900096694484218263031,19308073390912613901626484961196041513782355845078211342677885846652175659476067713918923564901475511465268718424112607331958205311989243,93546855011643839560087468471429487092376485869055]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 872236962361021106311522244233805270501407413488572061327212660172116969030289962525133805650467921795093166951703680177432133264510523758178691815600512251214950268033473584990347001334716671548884180174870519625911653091622689898774736687834765655922796871694526331067882698286077176784563488816635462936256594894080822601783466859580155705562231404016428158641436440582361810245234876635193061770341610694152999682430275608806324172447157314704430002258284034251194661840118937865059531657588955970612536149662985627794566284944223891060981803073149598263254912164293939270911178923217981000763771190469866066609893705755141635866612542988386455840251583043827951559402497152885115007551925501774039769547105693687402463316384629976030549101777718784974454923056489859302714201590470365707515506506776721056733777987597017688141530298560693466705612717486571786545836937292459338438702876125586858641934524467394347780041302057406158383739332790739555959228946181159575470329983971973200251995261829887645356797501805331330879681786777684307504704567745415893134088124095068207963963773694060163617270228415697094182620585199939086634846630223746547451199495714632594192899564011745441947364662113414455354474489742330213565273976196253567567506728444666397487124129991990023143618486375708467304787270959130799711153058445410009065388327927856983156383732359172019752359744265578044959133144107406129005443909733452146969869051034149737914657056410433512377623224849434960632929810357272245583442690807272379723073437305132981257570974733391585647148554201329192844846812836096636976316774752323094424903063361193599655151158308397308795549902849731678290203785964286305455411705979343549956977783659851699787102271668697130222560506602194950464705986575836282011981183153021693396843097337027814716790991272876645560588064012530558129689317843036783916618363860319798673954436558081104435756689440672447762413296289735949609903276686169462397517413764625651613907738943650303027439011557648296693376637194332019814491614610372163235521554148026376121774599016600002546720074264334389543191402803354261165965550925091465899739854136615154906142670899269841553238663389308266349720971261939014435917492363481413655380565343043324108429573358388100948822442437578125693113933960253297172411931503725751049522015701898630420994842713481721587566310105059169187523822615460068953263308580701263782690089924887055571989459421728011944274099182183644670325699951712105147380403460287707053698755843383254459703185100281171613772786034704452725837195484216161410951510354320252555887282358102113515879914410002381908034879670572128179269684645447577310993568073931874494862028273889411507380314788596486008481321678729249527034402427054903465922820277917289966220429671099276646717364)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [562238001036088902389264981448042287317616420779998541217728478656043313306145061230479899262019279369876]
def s20 := Replay.carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 149 s19 13824 (Replay.Compact.unpack 149 13824 2108672716930855362953824594427728281622675745011925992562293834504133968758579528998892072267469472668106862057314393570046019804148077742035004168797657623171966100877104372956184657948111211196669082233995757696851223703053198119130314917686398980503089674939777677312745433998059052449202689539096073267842761382886884664228099962670387664183983437402137593660330012547264358593290309149438067933469896324412281344623997606563433524776313030463421931713543378917145361192546211739456205739337936870430845648873810368892322960043255775026891882759800785202485219185581346535676185492457605483051720801495419526733153406657162951087016441143143238407470943505302226655338359118881595612389221851905080437600241234553308527771307647722815735490815080637996757464035280742730471401074816336387670504161388598198061498)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503058265599385434113199584953976701012053116002450641836505289365915224 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 13972
  rw [show get s20 13972 = 3618503058265599385434113199584953976701012053116002450641836505289365915224 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503058265599385434113199584953976701012053116002450641836505289365915224)
    (b1 : f 1 = true)
    (b2 : f 2 = false)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b5 : f 5 = false)
    (b9 : f 9 = true)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b17 : f 17 = false)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b33 : f 33 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b77 : f 77 = true)
    (b79 : f 79 = false)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b100 : f 100 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503058265599385434113199584953976701012053116002450641836505289365915224 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503058265599385434113199584953976701012053116002450641836505289365915224 : Nat).testBit z.val → z.val=3 ∨ z.val=4 ∨ z.val=6 ∨ z.val=9 ∨ z.val=10 ∨ z.val=19 ∨ z.val=25 ∨ z.val=27 ∨ z.val=34 ∨ z.val=40 ∨ z.val=45 ∨ z.val=53 ∨ z.val=66 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=155 ∨ z.val=158 ∨ z.val=169 ∨ z.val=173 ∨ z.val=181 ∨ z.val=200 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b5,b9,b12,b13,b17,b20,b22,b26,b33,b49,b51,b61,b65,b77,b79,b84,b86,b90,b100,b112,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have b2 : plus l z d 2 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 2 = true ↔ (∃ i,(z i).2.val=1 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 1 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j4.mp (eq.mp a))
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
  have b5 : plus l z d 5 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 5 = true ↔ (∃ i,(z i).2.val=4 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 4 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j9.mp (eq.mp a))
  have b9 : plus l z d 9 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 9 = true ↔ (∃ i,(z i).2.val=8 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 8 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j10.mpr trivial)
  have b12 : plus l z d 12 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 12 = true ↔ (∃ i,(z i).2.val=11 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 11 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j3.mpr trivial)
  have b13 : plus l z d 13 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 12 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 12 0) (portPin (p:=z) (d:=d) (t:=l) hp 12 0 ins (by decide))
  have b17 : plus l z d 17 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 17 = true ↔ (∃ i,(z i).2.val=16 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 16 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j5.mp (eq.mp a))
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
  have b33 : plus l z d 33 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 33 = true ↔ (∃ i,(z i).2.val=32 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 32 0) = true ↔ _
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
    exact Bool.eq_false_iff.mpr (fun a => j6.mp (eq.mp a))
  have b84 : plus l z d 84 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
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
  have b100 : plus l z d 100 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 100 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 35 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
  have b112 : plus l z d 112 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 112 = true ↔ (∃ i,(z i).2.val=47 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 47 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b5 b9 b12 b13 b17 b20 b22 b26 b33 b49 b51 b61 b65 b77 b79 b84 b86 b90 b100 b112 b113 b125
