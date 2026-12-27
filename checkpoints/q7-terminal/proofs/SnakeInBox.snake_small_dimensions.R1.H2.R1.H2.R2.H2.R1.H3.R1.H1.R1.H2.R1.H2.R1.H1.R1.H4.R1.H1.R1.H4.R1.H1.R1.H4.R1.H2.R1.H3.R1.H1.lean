import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (.fork (leaf 4440547) (leaf 4489617)) (.fork (leaf 101716973625397) (leaf 39729766433)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 83022725570691) (leaf 85214231748627))) (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 119307817394327) (leaf 56007327))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),(carry (bothC h 15 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 56628540203047) (leaf 4342095)) (.fork (leaf 4522485) (leaf 57842559)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 52615184480)) (.fork (leaf 131407143526599) (leaf 55597677))) (.fork (.fork (leaf 42548682827) (leaf 130306960629837)) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 16404059292234702979) (leaf 86322065858587)) (.fork (leaf 462973264647) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 54516201) (leaf 132505178595529)) (.fork (leaf 72018749857795) (leaf 138005018271867))) (.fork (.fork (leaf 130303738617901) (leaf 68727732019293)) (.fork (leaf 125908377247941) (leaf 51004375112))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (missingC h 35 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 52232641437727) (leaf 41206341687))) (.fork (.fork (leaf 4538759) (leaf 434381398715)) (.fork (leaf 112706183602189) (leaf 57236277)))) (.fork (.fork (.fork (leaf 87421576536091) (leaf 141303956250857)) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661))) (.fork (.fork (leaf 103915996946589) (leaf 4391265)) (.fork (leaf 113811198713999) (leaf 124806583574659))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(monoC true 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 475457037097) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (.fork (leaf 43433863667727) (leaf 4407735)) (.fork (leaf 53332555800657) (leaf 43219853397)))) (.fork (.fork (leaf 440421933773) (.fork (leaf 4489677) (leaf 138005018599635))) (.fork (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)) (.fork (leaf 38118957065) (leaf 4473219))))) :=
  ⟨⟨⟨(incC true 29 59 11 (by decide +kernel)),⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 6 13 3 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 34636831121435) (.fork (leaf 4538825) (leaf 120409073868827))) (.fork (.fork (leaf 56728311) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 139105066770555)) (.fork (leaf 4407763) (leaf 4391291))) (.fork (.fork (leaf 688339999733990169691568619526) (leaf 124807926014083)) (.fork (leaf 85222285795459) (leaf 452503003883))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 8 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4309257) (.fork (leaf 109412615250051) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4489629) (leaf 467537224469)) (.fork (leaf 67627146567755) (leaf 119307817394325)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 673)) (.fork (leaf 69823350956079) (leaf 54139323))) (.fork (.fork (leaf 44535523155985) (leaf 140204444672183)) (.fork (leaf 4522401) (leaf 89618989211651))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 113812943986823) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 455724622579) (leaf 25840603766799)) (.fork (leaf 42817151055) (leaf 88520954880137)))) (.fork (.fork (.fork (leaf 53598585) (leaf 1138971334737397541162416439372)) (.fork (leaf 470893077275) (leaf 132503030833321))) (.fork (.fork (leaf 67626072629275) (leaf 4424193)) (.fork (leaf 136903762026649) (leaf 107213323526147))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826438094895) (.fork (leaf 102815008776219) (leaf 4227393))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 132505178579145) (leaf 4489723)))) (.fork (.fork (leaf 4374829) (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42145980485) (leaf 110511187370119))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩,⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 435992208065) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 119311441764505) (leaf 4309357)) (.fork (leaf 4456857) (leaf 56367819)))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 54352341)) (.fork (leaf 4587983) (leaf 62127843418129))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 100616656707719)) (.fork (leaf 476933612333) (leaf 96214717030447))))) :=
  ⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 118211661586583) (.fork (leaf 15976165094388424707) (leaf 128108608430249))) (.fork (.fork (leaf 43756789853) (leaf 4407775)) (.fork (leaf 94018647187587) (leaf 53926305)))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 861672762837928402911926779932)) (.fork (leaf 52228882915343) (leaf 4440523))) (.fork (.fork (leaf 112707257344075) (leaf 48453926946)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 54, 102] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 4374827) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 1153833264669805403740172337234) (leaf 47832447049751)))) (.fork (.fork (.fork (leaf 49796268086) (leaf 55531042021381)) (.fork (leaf 4506083) (leaf 4538769))) (.fork (.fork (leaf 55220799) (leaf 134702591025205)) (.fork (leaf 138003407790235) (leaf 109411004637315))))) :=
  ⟨⟨⟨(incC true 13 26 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 14 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 112706183635021) (.fork (leaf 4407791) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 57056031) (leaf 136905372803241)) (.fork (leaf 136901614280873) (leaf 44964896879)))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 4588021)) (.fork (leaf 96210421899303) (leaf 4440533))) (.fork (.fork (leaf 55614063) (leaf 42682916941)) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 6 (by decide)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩,⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 88521357598865) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (.fork (leaf 67626206978075) (leaf 1267728283084220674326203465856)) (.fork (leaf 107211712913411) (leaf 1129066605497276867736515969096)))) (.fork (.fork (.fork (leaf 69826438291535) (leaf 16480603444543774819)) (.fork (leaf 817101480593356629586108497930) (leaf 130307497500845))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 4374801) (leaf 792339658304644129070137147440))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54663675) (.fork (leaf 4276601) (leaf 72022507954179))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 51407077454) (leaf 4473317)))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 623)) (.fork (leaf 92918464454791) (leaf 53205321))) (.fork (.fork (leaf 4358513) (leaf 1064685864255900868649226977326)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))))) :=
  ⟨⟨⟨(monoC true 11 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(monoC true 3 2 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42686259806) (.fork (leaf 113811198697607) (leaf 444985893593))) (.fork (.fork (leaf 44535388905489) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 141304358985951)))) (.fork (.fork (.fork (leaf 4391295) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 4587981))) (.fork (.fork (leaf 69826975162455) (leaf 136905641205941)) (.fork (leaf 106113677861009) (leaf 57662313))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),(monoC true 27 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 575) (.fork (leaf 4530727) (leaf 140203907735727))) (.fork (.fork (leaf 464852542219) (leaf 48051224604)) (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 137997233119323) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (.fork (leaf 140204578660475) (leaf 95115071037453)) (.fork (leaf 4522451) (leaf 117111747322053))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 9 (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 50601672770) (.fork (leaf 134706081079523) (leaf 99516339658901))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415)) (.fork (leaf 4972718) (leaf 53008689)))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 4571549)) (.fork (leaf 57105189) (leaf 131403384741935))) (.fork (.fork (leaf 68727060930605) (leaf 15940171481205268579)) (.fork (leaf 56187573) (leaf 138001260109979))))) :=
  ⟨⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 118, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(monoC true 2 1 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 45636067449) (.fork (leaf 113809185431687) (leaf 443643552467))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563)) (.fork (leaf 58022805) (leaf 4235779)))) (.fork (.fork (.fork (leaf 96214716899371) (leaf 4211071)) (.fork (leaf 127007083520135) (leaf 53823291506))) (.fork (.fork (leaf 641) (leaf 69827109511271)) (.fork (leaf 4588017) (leaf 88521223381137))))) :=
  ⟨⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57613155) (.fork (leaf 132503030833297) (leaf 4432411))) (.fork (.fork (leaf 4456905) (leaf 4342091)) (.fork (leaf 120406926319643) (leaf 464449839883)))) (.fork (.fork (.fork (leaf 4325697) (leaf 129207986053219)) (.fork (leaf 448207512287) (leaf 137997098901619))) (.fork (.fork (leaf 4588027) (leaf 1158785629363652716749034520660)) (.fork (leaf 52212482138) (leaf 95117218521101))))) :=
  ⟨⟨⟨(monoC true 27 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 68727597867061))) (.fork (.fork (leaf 141303956250817) (leaf 76425118900227)) (.fork (leaf 16516663028424859803) (leaf 4260169)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 124801482776611) (leaf 58399683))) (.fork (.fork (leaf 11545476112387) (leaf 96218744217647)) (.fork (leaf 53332287348809) (leaf 132506789388457))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),⟨(incC true 4 8 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 655) (.fork (leaf 112711552868493) (leaf 53959077))) (.fork (.fork (leaf 4211023) (leaf 1030033819615609698666218127392)) (.fork (leaf 473577759523) (leaf 99517816021045)))) (.fork (.fork (.fork (leaf 583) (leaf 4210975)) (.fork (leaf 88521223397517) (leaf 56908557))) (.fork (.fork (leaf 48856629288) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩⟩,⟨⟨(carry (missingC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 4555177))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 140204713140347)) (.fork (leaf 4243835) (leaf 4473315)))) (.fork (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 593) (leaf 4276533))) (.fork (.fork (leaf 138003407855771) (leaf 91818818592899)) (.fork (leaf 4342047) (leaf 1223161534459014884902752075886))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121506572230797) (.fork (leaf 4432411) (leaf 85214231748619))) (.fork (.fork (leaf 16079778123998781467) (leaf 101716973658265)) (.fork (leaf 871577492225609516479488393248) (leaf 665)))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 139105067245805))) (.fork (.fork (leaf 4424149) (leaf 66527500755017)) (.fork (leaf 52883652708) (leaf 455456154355))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 635) (.fork (leaf 437603017411) (leaf 68727329169461))) (.fork (.fork (leaf 57449295) (leaf 80823433846787)) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 86322065793051) (leaf 56531679))) (.fork (.fork (leaf 4309265) (leaf 792339658304644129070137081888)) (.fork (leaf 54532587) (leaf 114912858284177))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72019286728707) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4210967) (leaf 55401045)) (.fork (leaf 24740152582149) (leaf 4522421)))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 615)) (.fork (leaf 139103053652125) (leaf 4571527))) (.fork (.fork (leaf 4309361) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 139100905971885))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124801482793059) (.fork (leaf 5014110) (leaf 54303183))) (.fork (.fork (leaf 4407759) (leaf 53331750395977)) (.fork (leaf 135805189939383) (leaf 99517413531813)))) (.fork (.fork (.fork (leaf 58186665) (leaf 54494462076)) (.fork (leaf 4407703) (leaf 457066963705))) (.fork (.fork (leaf 645) (leaf 53778831)) (.fork (leaf 4506061) (leaf 66528440279095))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [115, 107, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 30 9 (by decide)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 4 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018599603) (.fork (leaf 57645927) (leaf 569))) (.fork (.fork (leaf 52229017165851) (leaf 4587977)) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 54876693)) (.fork (leaf 4210987) (leaf 132505178546321))) (.fork (.fork (leaf 137997233119347) (leaf 48934106603603)) (.fork (leaf 4489643) (leaf 140204578857083))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),⟨(monoC true 27 9 (by decide)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 98416693764227) (leaf 55253571))) (.fork (.fork (leaf 53332690001951) (leaf 40669405231)) (.fork (leaf 965653078595662189055595044870) (leaf 52822711)))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 121509793849421)) (.fork (leaf 4522397) (leaf 57088803))) (.fork (.fork (leaf 105015105675311) (leaf 67627146567723)) (.fork (leaf 16408510665058967587) (leaf 56171187))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel)),(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(incC true 1 2 1 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 45501833335) (leaf 69823350956063))) (.fork (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)) (.fork (leaf 53331750412361) (leaf 58006419)))) (.fork (.fork (.fork (leaf 107211175518211) (leaf 4555181)) (.fork (leaf 4587989) (leaf 69827243532351))) (.fork (.fork (leaf 43432789811215) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 1138976170883411369896697167948))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 106114751766673) (leaf 53332555767885))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 16480616639220310139)) (.fork (leaf 45631544647683) (leaf 4407743)))) (.fork (.fork (.fork (leaf 46843117578) (leaf 4260161)) (.fork (leaf 448073278175) (leaf 114912724066449))) (.fork (.fork (leaf 4391289) (leaf 58384685)) (.fork (leaf 65427317907539) (leaf 1158785629363639204299945443412))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel)),(endC h 21 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 59] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121510330736837) (.fork (leaf 51944013910) (leaf 629))) (.fork (.fork (leaf 4210999) (leaf 110512261111943)) (.fork (leaf 53330676293649) (leaf 67627683438675)))) (.fork (.fork (.fork (leaf 4456879) (leaf 138004616012003)) (.fork (leaf 4473241) (leaf 124802288115811))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 445254361817)) (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel)),⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 4407799) (leaf 58383297))) (.fork (.fork (leaf 105015105904687) (leaf 85214231765019)) (.fork (leaf 15971660945005240323) (leaf 136905372803301)))) (.fork (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653))) (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 18 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 103915996995637) (.fork (leaf 4596271) (leaf 52231030431771))) (.fork (.fork (leaf 56892171) (leaf 42336097181701)) (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)))) (.fork (.fork (.fork (leaf 55056939) (leaf 137996964552795)) (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 139105067163771) (leaf 4596271)) (.fork (leaf 61029942616163) (leaf 4571537))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 452368769771) (.fork (leaf 103915996749877) (leaf 91819355463811))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 112707257376845)) (.fork (leaf 4424093) (leaf 96218475782191)))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 85218258313243)) (.fork (leaf 67627280851043) (leaf 132506789159081))) (.fork (.fork (leaf 56138415) (leaf 871577492225609516479488393296)) (.fork (leaf 671) (leaf 54122937))))) :=
  ⟨⟨⟨(incC true 14 28 4 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750412365) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174)) (.fork (leaf 53332690051153) (leaf 5218380)))) (.fork (.fork (.fork (leaf 53582199) (leaf 1138976170883411369896696709196)) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040)) (.fork (leaf 16476099295160590435) (leaf 139104127393965))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)) (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 87421577486363) (.fork (leaf 125909315919971) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 54680061) (leaf 4301323)) (.fork (leaf 4407803) (leaf 4309293)))) (.fork (.fork (leaf 4268551) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 110510650499207)) (.fork (leaf 435857973953) (leaf 121510062301261))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 119311441764553) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 124801348558915)))) (.fork (.fork (.fork (leaf 5218911) (leaf 54335955)) (.fork (leaf 62128917192781) (leaf 96218610196615))) (.fork (.fork (leaf 476799378221) (leaf 96218744414255)) (.fork (leaf 141304358985919) (leaf 136904835915977))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 440690401997))) (.fork (.fork (leaf 136905641074869) (leaf 472369652513)) (.fork (leaf 4522419) (leaf 38655893521)))) (.fork (.fork (.fork (leaf 1168690358751333830316596461656) (leaf 52228882915351)) (.fork (leaf 114912858317003) (leaf 132507191861423))) (.fork (.fork (leaf 54431396159491) (leaf 127008828055651)) (.fork (leaf 55024167) (leaf 4571563))))) :=
  ⟨⟨⟨(monoC true 17 8 (by decide)),⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 117110136316053) (leaf 452771472107)) (.fork (leaf 69825498701855) (leaf 4473223)))) (.fork (.fork (.fork (leaf 53002939) (leaf 467805692693)) (.fork (leaf 66526963769417) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 138001260044443) (leaf 4342113))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 2 4 1 (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 681) (.fork (leaf 62128917192783) (leaf 124805778268291))) (.fork (.fork (leaf 475322802985) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (leaf 53746059) (.fork (leaf 54428711542787) (leaf 4424141))) (.fork (.fork (leaf 138005152948451) (leaf 40133315338245)) (.fork (leaf 68725987057741) (leaf 99513654485043))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 29 59 10 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 6 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 4473289))) (.fork (.fork (leaf 4391243) (leaf 102814740209691)) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (.fork (leaf 4358465) (leaf 133606032564323)) (.fork (leaf 132505178579089) (leaf 137997098901611))) (.fork (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428)) (.fork (leaf 66528037642343) (leaf 100615582834823))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 110512261177481) (leaf 53401953))) (.fork (.fork (leaf 130305886822477) (leaf 66528306044981)) (.fork (leaf 757673105447744466510940487698) (leaf 80823165411331)))) (.fork (.fork (.fork (leaf 16512158879041675419) (leaf 138004481728683)) (.fork (leaf 56498907) (leaf 4227345))) (.fork (.fork (leaf 140200551833775) (leaf 124802288148579)) (.fork (leaf 133) (leaf 131405532487823))))) :=
  ⟨⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54483429) (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 62128917192721) (leaf 478410187567)) (.fork (leaf 37933755179011) (leaf 131403384971311)))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 136904835899593)) (.fork (leaf 55990941) (leaf 106115288703145))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 35738221977645)) (.fork (leaf 112711552966797) (leaf 57826173))))) :=
  ⟨⟨⟨(monoC true 10 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702322573365) (.fork (leaf 134702322065461) (leaf 4587993))) (.fork (.fork (leaf 91818415939715) (leaf 121506840682651)) (.fork (leaf 466194883345) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (leaf 4424081) (leaf 139105066262651)) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 64328208916533)) (.fork (leaf 470624609051) (leaf 97318524526737))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,⟨(incC true 23 47 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1267728283084220669928156954752) (.fork (leaf 4276531) (leaf 89619526868995))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463)) (.fork (leaf 102814874558491) (leaf 463107498759)))) (.fork (.fork (.fork (leaf 4342033) (leaf 1104319288916514748262167855166)) (.fork (leaf 792339658304644129070137147424) (leaf 4260217))) (.fork (.fork (leaf 58384657) (leaf 72020360470531)) (.fork (leaf 65427317923927) (leaf 138004481400955))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243757) (.fork (leaf 4440549) (leaf 55417431))) (.fork (.fork (leaf 69825364353055) (leaf 41743278143)) (.fork (leaf 767577834835439091427274178582) (leaf 84122371432583)))) (.fork (.fork (.fork (leaf 53188935) (leaf 130306960662733)) (.fork (leaf 4334095) (leaf 57252663))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857)) (.fork (leaf 120406925860891) (leaf 901291679798411096616602468428))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)) (by decide +kernel)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 3 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 124801751228515) (leaf 5014111)) (.fork (leaf 54319569) (leaf 125906229502117)))) (.fork (.fork (.fork (leaf 476665144109) (leaf 96218744414351)) (.fork (leaf 141304358985967) (leaf 54628696190))) (.fork (.fork (leaf 132506789404873) (leaf 55810695)) (.fork (leaf 1183547452611514839356069363806) (leaf 440556167885))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 4538829) (leaf 66528440148023))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)) (.fork (leaf 472235418401) (leaf 4440499)))) (.fork (.fork (leaf 38521659407) (.fork (leaf 4505987) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 140203907735759) (leaf 4407707)) (.fork (leaf 114909770817673) (leaf 54893079))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119339) (.fork (leaf 4211027) (leaf 4506027))) (.fork (.fork (leaf 4243797) (leaf 140204578791547)) (.fork (leaf 124808731320451) (leaf 116008879808643)))) (.fork (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 69825498701903) (leaf 4972590))) (.fork (.fork (leaf 4407687) (leaf 53328528793617)) (.fork (leaf 911196409186092210184164016176) (leaf 4538781))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 467671458581) (.fork (leaf 141304358969585) (leaf 16404006515675783203))) (.fork (.fork (leaf 48933703852041) (leaf 460154348287)) (.fork (leaf 138001528610971) (leaf 4292961)))) (.fork (.fork (.fork (leaf 679) (leaf 96216999387271)) (.fork (leaf 54155709) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 136905775440055) (leaf 4571565)) (.fork (leaf 4465183) (leaf 945862961526514563876414799934))))) :=
  ⟨⟨⟨(incC true 24 49 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 118210990497927) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382)) (.fork (leaf 42951385169) (leaf 119310501748873)))) (.fork (.fork (.fork (leaf 1138976170883411369896697168012) (leaf 4555249)) (.fork (leaf 68725987057749) (leaf 4424137))) (.fork (.fork (leaf 16476112489837125755) (leaf 102814740275227)) (.fork (leaf 56695539) (leaf 4292929))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54712833) (.fork (leaf 137997233135739) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 4391293) (leaf 135805324288227)) (.fork (leaf 4440541) (leaf 92919001391241)))) (.fork (.fork (.fork (leaf 53385567) (leaf 67627683438643)) (.fork (leaf 53332555735117) (leaf 138004750229731))) (.fork (.fork (leaf 4522393) (leaf 124801482776643)) (.fork (leaf 931005867666333557035696324664) (leaf 53331750363153))))) :=
  ⟨⟨⟨(monoC true 11 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 4 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 478275953455) (leaf 7147429601283))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 101717107974297) (leaf 43891023967)))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852)) (.fork (leaf 57809787) (leaf 861672761804897222335639683100))) (.fork (.fork (leaf 39058595863) (leaf 762606125262424593148619816980)) (.fork (leaf 78624276406403) (leaf 708149458509379421723259224078))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel)),⟨(incC true 31 62 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506059) (.fork (leaf 140203773255855) (leaf 466060649233))) (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (leaf 58384753) (leaf 4407723)) (.fork (leaf 139105067032699) (leaf 4358523))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 55 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 55237185) (leaf 109411541508227))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 4440477)) (.fork (leaf 57072417) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 35738356146207))) (.fork (.fork (leaf 443375084243) (leaf 4489633)) (.fork (leaf 57990033) (leaf 4489645))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),⟨(monoC true 14 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 8 16 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522453) (.fork (leaf 53286355050) (leaf 55630449))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)) (.fork (leaf 97318390276241) (leaf 119311307448473)))) (.fork (.fork (leaf 107212249784323) (.fork (leaf 4211019) (leaf 87421577420827))) (.fork (.fork (leaf 14844950634499) (leaf 127008827564131)) (.fork (leaf 46574649350) (leaf 447939044063))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 2 (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141303956299993) (.fork (leaf 4440571) (leaf 4358445))) (.fork (.fork (leaf 4292989) (leaf 42334217674757)) (.fork (leaf 625) (leaf 767577834835439091427274276902)))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 130306155323469)) (.fork (leaf 67627817787491) (leaf 53332287299657))) (.fork (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)) (.fork (leaf 445120127705) (leaf 53331750395921))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(incC true 9 19 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58219437) (.fork (leaf 649) (leaf 85221748859011))) (.fork (.fork (leaf 139104664461493) (leaf 861672762837914890463374573596)) (.fork (leaf 577) (leaf 4563499)))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 112706183602251)) (.fork (leaf 4522395) (leaf 56875785))) (.fork (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)) (.fork (leaf 55040553) (leaf 137996964618331))))) :=
  ⟨⟨⟨(monoC true 30 11 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 58384737) (leaf 138005018534011))) (.fork (.fork (leaf 68727732084829) (leaf 65427854876743)) (.fork (leaf 117110136348821) (leaf 4440501)))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 112707257475149)) (.fork (leaf 1064700371882249584611597336622) (leaf 86322064891931))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605)) (.fork (leaf 4366867) (leaf 443777786579))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(incC true 8 16 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53331750412305) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 4268551) (leaf 135804250415303)) (.fork (leaf 119311441272983) (leaf 643)))) (.fork (.fork (.fork (leaf 53762445) (leaf 4440525)) (.fork (leaf 138005287166179) (leaf 57629541))) (.fork (.fork (leaf 4588033) (leaf 4465183)) (.fork (leaf 4506057) (leaf 120406926254107))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 6 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 464584073995) (.fork (leaf 47380054034) (leaf 4374849))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 58384705)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913))) (.fork (.fork (leaf 118207768879239) (leaf 633)) (.fork (leaf 110512261243017) (leaf 437468783299))))) :=
  ⟨⟨⟨(incC true 22 44 7 (by decide +kernel)),⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528305913909) (.fork (leaf 57432909) (leaf 99517815234611))) (.fork (.fork (leaf 119311441666201) (leaf 89619258433539)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)))) (.fork (.fork (.fork (leaf 16408563441617887363) (leaf 87421711769627)) (.fork (leaf 56515293) (leaf 4260113))) (.fork (.fork (leaf 4407695) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 7129))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),⟨(monoC true 26 7 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 53975463) (leaf 4473333))) (.fork (.fork (leaf 473711993635) (leaf 44535120011273)) (.fork (leaf 103916265447477) (leaf 4243805)))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 56924943)) (.fork (leaf 49259331630) (leaf 4407779))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(monoC true 7 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩,⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4211067))) (.fork (.fork (leaf 4440547) (leaf 4489617)) (.fork (leaf 101716973625397) (leaf 39729766433)))) (.fork (.fork (leaf 138003676356763) (.fork (leaf 83022725570691) (leaf 85214231748627))) (.fork (.fork (leaf 16084282273381965851) (leaf 128108474212521)) (.fork (leaf 119307817394327) (leaf 56007327))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 56628540203047) (leaf 4342095)) (.fork (leaf 4522485) (leaf 57842559)))) (.fork (.fork (.fork (leaf 130303738880045) (leaf 52615184480)) (.fork (leaf 131407143526599) (leaf 55597677))) (.fork (.fork (leaf 42548682827) (leaf 130306960629837)) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939)))))) (.fork (.fork (.fork (.fork (leaf 97318524526761) (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 16404059292234702979) (leaf 86322065858587)) (.fork (leaf 462973264647) (leaf 792339658304644127970357018656)))) (.fork (.fork (.fork (leaf 54516201) (leaf 132505178595529)) (.fork (leaf 72018749857795) (leaf 138005018271867))) (.fork (.fork (leaf 130303738617901) (leaf 68727732019293)) (.fork (leaf 125908377247941) (leaf 51004375112))))) (.fork (.fork (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 52232641437727) (leaf 41206341687))) (.fork (.fork (leaf 4538759) (leaf 434381398715)) (.fork (leaf 112706183602189) (leaf 57236277)))) (.fork (.fork (.fork (leaf 87421576536091) (leaf 141303956250857)) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661))) (.fork (.fork (leaf 103915996946589) (leaf 4391265)) (.fork (leaf 113811198713999) (leaf 124806583574659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 475457037097) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (.fork (leaf 43433863667727) (leaf 4407735)) (.fork (leaf 53332555800657) (leaf 43219853397)))) (.fork (.fork (leaf 440421933773) (.fork (leaf 4489677) (leaf 138005018599635))) (.fork (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506)) (.fork (leaf 38118957065) (leaf 4473219))))) (.fork (.fork (.fork (leaf 34636831121435) (.fork (leaf 4538825) (leaf 120409073868827))) (.fork (.fork (leaf 56728311) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307)))) (.fork (.fork (.fork (leaf 95119231787051) (leaf 139105066770555)) (.fork (leaf 4407763) (leaf 4391291))) (.fork (.fork (leaf 688339999733990169691568619526) (leaf 124807926014083)) (.fork (leaf 85222285795459) (leaf 452503003883)))))) (.fork (.fork (.fork (.fork (leaf 4309257) (.fork (leaf 109412615250051) (leaf 911196409186092210184163819568))) (.fork (.fork (leaf 4489629) (leaf 467537224469)) (.fork (leaf 67627146567755) (leaf 119307817394325)))) (.fork (.fork (.fork (leaf 460020114175) (leaf 673)) (.fork (leaf 69823350956079) (leaf 54139323))) (.fork (.fork (leaf 44535523155985) (leaf 140204444672183)) (.fork (leaf 4522401) (leaf 89618989211651))))) (.fork (.fork (.fork (leaf 4506029) (.fork (leaf 113812943986823) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 455724622579) (leaf 25840603766799)) (.fork (leaf 42817151055) (leaf 88520954880137)))) (.fork (.fork (.fork (leaf 53598585) (leaf 1138971334737397541162416439372)) (.fork (leaf 470893077275) (leaf 132503030833321))) (.fork (.fork (leaf 67626072629275) (leaf 4424193)) (.fork (leaf 136903762026649) (leaf 107213323526147)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826438094895) (.fork (leaf 102815008776219) (leaf 4227393))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 132505178579145) (leaf 4489723)))) (.fork (.fork (leaf 4374829) (.fork (leaf 1158785629363652716748094996564) (leaf 51809779796))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42145980485) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 435992208065) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 119311441764505) (leaf 4309357)) (.fork (leaf 4456857) (leaf 56367819)))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 54352341)) (.fork (leaf 4587983) (leaf 62127843418129))) (.fork (.fork (leaf 1242968575382764907675556429942) (leaf 100616656707719)) (.fork (leaf 476933612333) (leaf 96214717030447)))))) (.fork (.fork (.fork (.fork (leaf 118211661586583) (.fork (leaf 15976165094388424707) (leaf 128108608430249))) (.fork (.fork (leaf 43756789853) (leaf 4407775)) (.fork (leaf 94018647187587) (leaf 53926305)))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 861672762837928402911926779932)) (.fork (leaf 52228882915343) (leaf 4440523))) (.fork (.fork (leaf 112707257344075) (leaf 48453926946)) (.fork (leaf 129207851573347) (leaf 990414902064831194602836918288))))) (.fork (.fork (.fork (leaf 450892194535) (.fork (leaf 4374827) (leaf 1049843277505555235159850156072))) (.fork (.fork (leaf 4571561) (leaf 139105067229307)) (.fork (leaf 1153833264669805403740172337234) (leaf 47832447049751)))) (.fork (.fork (.fork (leaf 49796268086) (leaf 55531042021381)) (.fork (leaf 4506083) (leaf 4538769))) (.fork (.fork (leaf 55220799) (leaf 134702591025205)) (.fork (leaf 138003407790235) (leaf 109411004637315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112706183635021) (.fork (leaf 4407791) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 57056031) (leaf 136905372803241)) (.fork (leaf 136901614280873) (leaf 44964896879)))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 4588021)) (.fork (leaf 96210421899303) (leaf 4440533))) (.fork (.fork (leaf 55614063) (leaf 42682916941)) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860))))) (.fork (.fork (.fork (leaf 88521357598865) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (.fork (leaf 67626206978075) (leaf 1267728283084220674326203465856)) (.fork (leaf 107211712913411) (leaf 1129066605497276867736515969096)))) (.fork (.fork (.fork (leaf 69826438291535) (leaf 16480603444543774819)) (.fork (leaf 817101480593356629586108497930) (leaf 130307497500845))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 4374801) (leaf 792339658304644129070137147440)))))) (.fork (.fork (.fork (.fork (leaf 54663675) (.fork (leaf 4276601) (leaf 72022507954179))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 4243837)) (.fork (leaf 51407077454) (leaf 4473317)))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 623)) (.fork (leaf 92918464454791) (leaf 53205321))) (.fork (.fork (leaf 4358513) (leaf 1064685864255900868649226977326)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))))) (.fork (.fork (.fork (leaf 42686259806) (.fork (leaf 113811198697607) (leaf 444985893593))) (.fork (.fork (leaf 44535388905489) (leaf 100617059377319)) (.fork (leaf 58203051) (leaf 141304358985951)))) (.fork (.fork (.fork (leaf 4391295) (leaf 457201197817)) (.fork (leaf 4522423) (leaf 4587981))) (.fork (.fork (leaf 69826975162455) (leaf 136905641205941)) (.fork (leaf 106113677861009) (leaf 57662313))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (.fork (leaf 4530727) (leaf 140203907735727))) (.fork (.fork (leaf 464852542219) (leaf 48051224604)) (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 137997233119323) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))) (.fork (.fork (leaf 140204578660475) (leaf 95115071037453)) (.fork (leaf 4522451) (leaf 117111747322053))))) (.fork (.fork (.fork (leaf 50601672770) (.fork (leaf 134706081079523) (leaf 99516339658901))) (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415)) (.fork (leaf 4972718) (leaf 53008689)))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 4571549)) (.fork (leaf 57105189) (leaf 131403384741935))) (.fork (.fork (leaf 68727060930605) (leaf 15940171481205268579)) (.fork (leaf 56187573) (leaf 138001260109979)))))) (.fork (.fork (.fork (.fork (leaf 45636067449) (.fork (leaf 113809185431687) (leaf 443643552467))) (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563)) (.fork (leaf 58022805) (leaf 4235779)))) (.fork (.fork (.fork (leaf 96214716899371) (leaf 4211071)) (.fork (leaf 127007083520135) (leaf 53823291506))) (.fork (.fork (leaf 641) (leaf 69827109511271)) (.fork (leaf 4588017) (leaf 88521223381137))))) (.fork (.fork (.fork (leaf 57613155) (.fork (leaf 132503030833297) (leaf 4432411))) (.fork (.fork (leaf 4456905) (leaf 4342091)) (.fork (leaf 120406926319643) (leaf 464449839883)))) (.fork (.fork (.fork (leaf 4325697) (leaf 129207986053219)) (.fork (leaf 448207512287) (leaf 137997098901619))) (.fork (.fork (leaf 4588027) (leaf 1158785629363652716749034520660)) (.fork (leaf 52212482138) (leaf 95117218521101))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 437334549187) (leaf 68727597867061))) (.fork (.fork (leaf 141303956250817) (leaf 76425118900227)) (.fork (leaf 16516663028424859803) (leaf 4260169)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 124801482776611) (leaf 58399683))) (.fork (.fork (leaf 11545476112387) (leaf 96218744217647)) (.fork (leaf 53332287348809) (leaf 132506789388457))))) (.fork (.fork (.fork (leaf 655) (.fork (leaf 112711552868493) (leaf 53959077))) (.fork (.fork (leaf 4211023) (leaf 1030033819615609698666218127392)) (.fork (leaf 473577759523) (leaf 99517816021045)))) (.fork (.fork (.fork (leaf 583) (leaf 4210975)) (.fork (leaf 88521223397517) (leaf 56908557))) (.fork (.fork (leaf 48856629288) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4424105) (leaf 4555177))) (.fork (.fork (leaf 841863304062539150880236142612) (leaf 140204713140347)) (.fork (leaf 4243835) (leaf 4473315)))) (.fork (.fork (.fork (leaf 4506001) (leaf 101716973494325)) (.fork (leaf 593) (leaf 4276533))) (.fork (.fork (leaf 138003407855771) (leaf 91818818592899)) (.fork (leaf 4342047) (leaf 1223161534459014884902752075886))))) (.fork (.fork (.fork (leaf 121506572230797) (.fork (leaf 4432411) (leaf 85214231748619))) (.fork (.fork (leaf 16079778123998781467) (leaf 101716973658265)) (.fork (leaf 871577492225609516479488393248) (leaf 665)))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 139105067245805))) (.fork (.fork (leaf 4424149) (leaf 66527500755017)) (.fork (leaf 52883652708) (leaf 455456154355)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 635) (.fork (leaf 437603017411) (leaf 68727329169461))) (.fork (.fork (leaf 57449295) (leaf 80823433846787)) (.fork (leaf 1129071441495703231432567619656) (leaf 69826572574767)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 86322065793051) (leaf 56531679))) (.fork (.fork (leaf 4309265) (leaf 792339658304644129070137081888)) (.fork (leaf 54532587) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 72019286728707) (.fork (leaf 138004481663099) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4210967) (leaf 55401045)) (.fork (leaf 24740152582149) (leaf 4522421)))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 615)) (.fork (leaf 139103053652125) (leaf 4571527))) (.fork (.fork (leaf 4309361) (leaf 68726792233005)) (.fork (leaf 16516627844052246619) (leaf 139100905971885)))))) (.fork (.fork (.fork (.fork (leaf 124801482793059) (.fork (leaf 5014110) (leaf 54303183))) (.fork (.fork (leaf 4407759) (leaf 53331750395977)) (.fork (leaf 135805189939383) (leaf 99517413531813)))) (.fork (.fork (.fork (leaf 58186665) (leaf 54494462076)) (.fork (leaf 4407703) (leaf 457066963705))) (.fork (.fork (leaf 645) (leaf 53778831)) (.fork (leaf 4506061) (leaf 66528440279095))))) (.fork (.fork (.fork (leaf 138005018599603) (.fork (leaf 57645927) (leaf 569))) (.fork (.fork (leaf 52229017165851) (leaf 4587977)) (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 54876693)) (.fork (leaf 4210987) (leaf 132505178546321))) (.fork (.fork (leaf 137997233119347) (leaf 48934106603603)) (.fork (leaf 4489643) (leaf 140204578857083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (.fork (leaf 98416693764227) (leaf 55253571))) (.fork (.fork (leaf 53332690001951) (leaf 40669405231)) (.fork (leaf 965653078595662189055595044870) (leaf 52822711)))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 121509793849421)) (.fork (leaf 4522397) (leaf 57088803))) (.fork (.fork (leaf 105015105675311) (leaf 67627146567723)) (.fork (leaf 16408510665058967587) (leaf 56171187))))) (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 45501833335) (leaf 69823350956063))) (.fork (.fork (leaf 443509318355) (leaf 1143928535060736335292688089166)) (.fork (leaf 53331750412361) (leaf 58006419)))) (.fork (.fork (.fork (leaf 107211175518211) (leaf 4555181)) (.fork (leaf 4587989) (leaf 69827243532351))) (.fork (.fork (leaf 43432789811215) (leaf 1084509830362490931464203714614)) (.fork (leaf 639) (leaf 1138976170883411369896697167948)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 106114751766673) (leaf 53332555767885))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 16480616639220310139)) (.fork (leaf 45631544647683) (leaf 4407743)))) (.fork (.fork (.fork (leaf 46843117578) (leaf 4260161)) (.fork (leaf 448073278175) (leaf 114912724066449))) (.fork (.fork (leaf 4391289) (leaf 58384685)) (.fork (leaf 65427317907539) (leaf 1158785629363639204299945443412))))) (.fork (.fork (.fork (leaf 121510330736837) (.fork (leaf 51944013910) (leaf 629))) (.fork (.fork (leaf 4210999) (leaf 110512261111943)) (.fork (leaf 53330676293649) (leaf 67627683438675)))) (.fork (.fork (.fork (leaf 4456879) (leaf 138004616012003)) (.fork (leaf 4473241) (leaf 124802288115811))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 445254361817)) (.fork (leaf 114912858317001) (leaf 931005867666333555936184696888)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 4407799) (leaf 58383297))) (.fork (.fork (leaf 105015105904687) (leaf 85214231765019)) (.fork (leaf 15971660945005240323) (leaf 136905372803301)))) (.fork (.fork (leaf 55958169) (.fork (leaf 101717107974313) (leaf 653))) (.fork (.fork (leaf 111610833232003) (leaf 53942691)) (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670))))) (.fork (.fork (.fork (leaf 103915996995637) (.fork (leaf 4596271) (leaf 52231030431771))) (.fork (.fork (leaf 56892171) (leaf 42336097181701)) (.fork (leaf 129207851311203) (leaf 990414901474535384244131266576)))) (.fork (.fork (.fork (leaf 55056939) (leaf 137996964552795)) (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 139105067163771) (leaf 4596271)) (.fork (leaf 61029942616163) (leaf 4571537)))))) (.fork (.fork (.fork (.fork (leaf 452368769771) (.fork (leaf 103915996749877) (leaf 91819355463811))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 112707257376845)) (.fork (leaf 4424093) (leaf 96218475782191)))) (.fork (.fork (.fork (leaf 53332287332425) (leaf 85218258313243)) (.fork (leaf 67627280851043) (leaf 132506789159081))) (.fork (.fork (leaf 56138415) (leaf 871577492225609516479488393296)) (.fork (leaf 671) (leaf 54122937))))) (.fork (.fork (.fork (leaf 53331750412365) (.fork (leaf 473980461859) (leaf 4440493))) (.fork (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174)) (.fork (leaf 53332690051153) (leaf 5218380)))) (.fork (.fork (.fork (leaf 53582199) (leaf 1138976170883411369896696709196)) (.fork (leaf 4456945) (leaf 470758843163))) (.fork (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040)) (.fork (leaf 16476099295160590435) (leaf 139104127393965))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87421577486363) (.fork (leaf 125909315919971) (leaf 792339655980340863884071403552))) (.fork (.fork (leaf 54680061) (leaf 4301323)) (.fork (leaf 4407803) (leaf 4309293)))) (.fork (.fork (leaf 4268551) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 110510650499207)) (.fork (leaf 435857973953) (leaf 121510062301261))))) (.fork (.fork (.fork (leaf 4391281) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 119311441764553) (leaf 812149115899509319876720771140)) (.fork (leaf 56351433) (leaf 124801348558915)))) (.fork (.fork (.fork (leaf 5218911) (leaf 54335955)) (.fork (leaf 62128917192781) (leaf 96218610196615))) (.fork (.fork (leaf 476799378221) (leaf 96218744414255)) (.fork (leaf 141304358985919) (leaf 136904835915977)))))) (.fork (.fork (.fork (.fork (leaf 55827081) (.fork (leaf 43488321625) (leaf 440690401997))) (.fork (.fork (leaf 136905641074869) (leaf 472369652513)) (.fork (leaf 4522419) (leaf 38655893521)))) (.fork (.fork (.fork (leaf 1168690358751333830316596461656) (leaf 52228882915351)) (.fork (leaf 114912858317003) (leaf 132507191861423))) (.fork (.fork (leaf 54431396159491) (leaf 127008828055651)) (.fork (leaf 55024167) (leaf 4571563))))) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 117110136316053) (leaf 452771472107)) (.fork (leaf 69825498701855) (leaf 4473223)))) (.fork (.fork (.fork (leaf 53002939) (leaf 467805692693)) (.fork (leaf 66526963769417) (leaf 62129722466349))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 138001260044443) (leaf 4342113)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 681) (.fork (leaf 62128917192783) (leaf 124805778268291))) (.fork (.fork (leaf 475322802985) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283)))) (.fork (.fork (leaf 53746059) (.fork (leaf 54428711542787) (leaf 4424141))) (.fork (.fork (leaf 138005152948451) (leaf 40133315338245)) (.fork (leaf 68725987057741) (leaf 99513654485043))))) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 4440451) (leaf 4473289))) (.fork (.fork (leaf 4391243) (leaf 102814740209691)) (.fork (leaf 56711925) (leaf 47245819920)))) (.fork (.fork (.fork (leaf 4358465) (leaf 133606032564323)) (.fork (leaf 132505178579089) (leaf 137997098901611))) (.fork (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428)) (.fork (leaf 66528037642343) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 42414448713) (.fork (leaf 110512261177481) (leaf 53401953))) (.fork (.fork (leaf 130305886822477) (leaf 66528306044981)) (.fork (leaf 757673105447744466510940487698) (leaf 80823165411331)))) (.fork (.fork (.fork (leaf 16512158879041675419) (leaf 138004481728683)) (.fork (leaf 56498907) (leaf 4227345))) (.fork (.fork (leaf 140200551833775) (leaf 124802288148579)) (.fork (leaf 133) (leaf 131405532487823))))) (.fork (.fork (.fork (leaf 54483429) (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 62128917192721) (leaf 478410187567)) (.fork (leaf 37933755179011) (leaf 131403384971311)))) (.fork (.fork (.fork (leaf 66526963769431) (leaf 136904835899593)) (.fork (leaf 55990941) (leaf 106115288703145))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 35738221977645)) (.fork (leaf 112711552966797) (leaf 57826173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702322573365) (.fork (leaf 134702322065461) (leaf 4587993))) (.fork (.fork (leaf 91818415939715) (leaf 121506840682651)) (.fork (leaf 466194883345) (leaf 1193447346517305449837751713954)))) (.fork (.fork (.fork (leaf 4424081) (leaf 139105066262651)) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 64328208916533)) (.fork (leaf 470624609051) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 1267728283084220669928156954752) (.fork (leaf 4276531) (leaf 89619526868995))) (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463)) (.fork (leaf 102814874558491) (leaf 463107498759)))) (.fork (.fork (.fork (leaf 4342033) (leaf 1104319288916514748262167855166)) (.fork (leaf 792339658304644129070137147424) (leaf 4260217))) (.fork (.fork (leaf 58384657) (leaf 72020360470531)) (.fork (leaf 65427317923927) (leaf 138004481400955)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (.fork (leaf 4440549) (leaf 55417431))) (.fork (.fork (leaf 69825364353055) (leaf 41743278143)) (.fork (leaf 767577834835439091427274178582) (leaf 84122371432583)))) (.fork (.fork (.fork (leaf 53188935) (leaf 130306960662733)) (.fork (leaf 4334095) (leaf 57252663))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857)) (.fork (leaf 120406925860891) (leaf 901291679798411096616602468428))))) (.fork (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 124801751228515) (leaf 5014111)) (.fork (leaf 54319569) (leaf 125906229502117)))) (.fork (.fork (.fork (leaf 476665144109) (leaf 96218744414351)) (.fork (leaf 141304358985967) (leaf 54628696190))) (.fork (.fork (leaf 132506789404873) (leaf 55810695)) (.fork (leaf 1183547452611514839356069363806) (leaf 440556167885))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 4538829) (leaf 66528440148023))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)) (.fork (leaf 472235418401) (leaf 4440499)))) (.fork (.fork (leaf 38521659407) (.fork (leaf 4505987) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 140203907735759) (leaf 4407707)) (.fork (leaf 114909770817673) (leaf 54893079))))) (.fork (.fork (.fork (leaf 137997233119339) (.fork (leaf 4211027) (leaf 4506027))) (.fork (.fork (leaf 4243797) (leaf 140204578791547)) (.fork (leaf 124808731320451) (leaf 116008879808643)))) (.fork (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 69825498701903) (leaf 4972590))) (.fork (.fork (leaf 4407687) (leaf 53328528793617)) (.fork (leaf 911196409186092210184164016176) (leaf 4538781)))))) (.fork (.fork (.fork (.fork (leaf 467671458581) (.fork (leaf 141304358969585) (leaf 16404006515675783203))) (.fork (.fork (leaf 48933703852041) (leaf 460154348287)) (.fork (leaf 138001528610971) (leaf 4292961)))) (.fork (.fork (.fork (leaf 679) (leaf 96216999387271)) (.fork (leaf 54155709) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 136905775440055) (leaf 4571565)) (.fork (leaf 4465183) (leaf 945862961526514563876414799934))))) (.fork (.fork (.fork (leaf 118210990497927) (.fork (leaf 53689057392) (leaf 455858856691))) (.fork (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382)) (.fork (leaf 42951385169) (leaf 119310501748873)))) (.fork (.fork (.fork (leaf 1138976170883411369896697168012) (leaf 4555249)) (.fork (leaf 68725987057749) (leaf 4424137))) (.fork (.fork (leaf 16476112489837125755) (leaf 102814740275227)) (.fork (leaf 56695539) (leaf 4292929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54712833) (.fork (leaf 137997233135739) (leaf 1158785629216065251710269030484))) (.fork (.fork (leaf 4391293) (leaf 135805324288227)) (.fork (leaf 4440541) (leaf 92919001391241)))) (.fork (.fork (.fork (leaf 53385567) (leaf 67627683438643)) (.fork (leaf 53332555735117) (leaf 138004750229731))) (.fork (.fork (leaf 4522393) (leaf 124801482776643)) (.fork (leaf 931005867666333557035696324664) (leaf 53331750363153))))) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 478275953455) (leaf 7147429601283))) (.fork (.fork (leaf 132506789388489) (leaf 55974555)) (.fork (leaf 101717107974297) (leaf 43891023967)))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852)) (.fork (leaf 57809787) (leaf 861672761804897222335639683100))) (.fork (.fork (leaf 39058595863) (leaf 762606125262424593148619816980)) (.fork (leaf 78624276406403) (leaf 708149458509379421723259224078)))))) (.fork (.fork (.fork (.fork (leaf 4506059) (.fork (leaf 140203773255855) (leaf 466060649233))) (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 1049828770395719859609753681960)))) (.fork (.fork (.fork (leaf 58384753) (leaf 4407723)) (.fork (leaf 139105067032699) (leaf 4358523))) (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003))))) (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 55237185) (leaf 109411541508227))) (.fork (.fork (leaf 911196409186092210183895384112) (leaf 4440477)) (.fork (leaf 57072417) (leaf 66526963769429)))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 35738356146207))) (.fork (.fork (leaf 443375084243) (leaf 4489633)) (.fork (leaf 57990033) (leaf 4489645)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522453) (.fork (leaf 53286355050) (leaf 55630449))) (.fork (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)) (.fork (leaf 97318390276241) (leaf 119311307448473)))) (.fork (.fork (leaf 107212249784323) (.fork (leaf 4211019) (leaf 87421577420827))) (.fork (.fork (leaf 14844950634499) (leaf 127008827564131)) (.fork (leaf 46574649350) (leaf 447939044063))))) (.fork (.fork (.fork (leaf 141303956299993) (.fork (leaf 4440571) (leaf 4358445))) (.fork (.fork (leaf 4292989) (leaf 42334217674757)) (.fork (leaf 625) (leaf 767577834835439091427274276902)))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 130306155323469)) (.fork (leaf 67627817787491) (leaf 53332287299657))) (.fork (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)) (.fork (leaf 445120127705) (leaf 53331750395921)))))) (.fork (.fork (.fork (.fork (leaf 58219437) (.fork (leaf 649) (leaf 85221748859011))) (.fork (.fork (leaf 139104664461493) (leaf 861672762837914890463374573596)) (.fork (leaf 577) (leaf 4563499)))) (.fork (.fork (.fork (leaf 34636696870927) (leaf 112706183602251)) (.fork (leaf 4522395) (leaf 56875785))) (.fork (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)) (.fork (leaf 55040553) (leaf 137996964618331))))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (.fork (leaf 58384737) (leaf 138005018534011))) (.fork (.fork (leaf 68727732084829) (leaf 65427854876743)) (.fork (leaf 117110136348821) (leaf 4440501)))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 112707257475149)) (.fork (leaf 1064700371882249584611597336622) (leaf 86322064891931))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605)) (.fork (leaf 4366867) (leaf 443777786579))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53331750412305) (.fork (leaf 124806046703747) (leaf 58039191))) (.fork (.fork (leaf 4268551) (leaf 135804250415303)) (.fork (leaf 119311441272983) (leaf 643)))) (.fork (.fork (.fork (leaf 53762445) (leaf 4440525)) (.fork (leaf 138005287166179) (leaf 57629541))) (.fork (.fork (leaf 4588033) (leaf 4465183)) (.fork (leaf 4506057) (leaf 120406926254107))))) (.fork (.fork (.fork (leaf 464584073995) (.fork (leaf 47380054034) (leaf 4374849))) (.fork (.fork (leaf 125909316690019) (leaf 54843921)) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)))) (.fork (.fork (.fork (leaf 836910939368709853920291733522) (leaf 58384705)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913))) (.fork (.fork (leaf 118207768879239) (leaf 633)) (.fork (leaf 110512261243017) (leaf 437468783299)))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (.fork (leaf 57432909) (leaf 99517815234611))) (.fork (.fork (leaf 119311441666201) (leaf 89619258433539)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)))) (.fork (.fork (.fork (leaf 16408563441617887363) (leaf 87421711769627)) (.fork (leaf 56515293) (leaf 4260113))) (.fork (.fork (leaf 4407695) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 7129))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 53975463) (leaf 4473333))) (.fork (.fork (leaf 473711993635) (leaf 44535120011273)) (.fork (leaf 103916265447477) (leaf 4243805)))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 56924943)) (.fork (leaf 49259331630) (leaf 4407779))) (.fork (.fork (leaf 4456849) (leaf 140204577906811)) (.fork (leaf 841863304062557166928214392852) (leaf 4473257)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973958,984185451737702101558333458,120139825651574157971476,984185451792022408108281878,120139825651606370488344,105665760641232717844510,4376341768697282874661108975269075587139,64095750325580225478420028559436,3961659608259595000986059673678,14383355602767951,127596536630518583382,116292382422731106390103,8451416384296620163979120730,8448998237527640862274719836,8448998237509485726276882525,8451416384296690532723298399,559878120757257931113495510918467711,4376345500660649946568466981563312214149,147384471696,65881030035048251191742142430974104,8212023098997335974059544730,8313575523995877288760840356,3822993396831870252159535780005,36775956646,38386765991,38923702440,40534511785,43219194026,49125494955,51273240748,51810177197,52884050094,53957922991,54494859440,55568732337,56105668786,56642605235,57179541684,58253414581,59327287478,59864223927,62548906168,64159715513,64696651962,66307461307,66844397756,170744811709,7933077041195102842633949374,1901354979520,1907260625089,127989809984170758339,70363060031578063471875343061197,15624128417435854,15575371702440143,1038482444534174224814290,8451416384314775299976958190,303476245283290184458277107,7824191961460051536177631477,14334971185565949,2414432684983263628590879497600139828944789905182985,1761687081226,6992121105294975251100876247308,146312696078,170726461711,305741993610885359085577106872766697744,150605435153,145238757652,146312433941,86238722273439383881367815941645631050595296612638,147384996127,7824196683826534405822845218,281811264703101614960239757234191733028,1742373334908354721985746282562897027502374,133426352424,114098213163,88065688506734300762017215771376346345883749060915,4375833734901530607620329944518863458624,118260847290719539522,103009051139467647226179,121467608145554379081,117432083801528930647,281815159004974887521045105129060307289,252573684006177816238196290913606439258,300707184746433506198922790395136668961347834218,8153984033592630577723019629,106551312390378294972782,281815158975264327168581929053797486959,265865153430275555696232120871325012339,91719977986751634469926901208583196203020626432378,150606221692,1840079802749,959924146214113622600290687,535943926570914310802371699988861312,539513630661157004796986416215200130,543083334751399698791601132441538948,544868186796521045788908490554708357,328339924373105307060460657119346495878,89162127092199144606650601701643293897115918668169,15324652449206669,1797660381584,1803565961617,15320253865824658,37808897559263344393583656522289558,340303219753805023871698071311899169176,20182292932555094292246288791279929949570115919937638811,1031704150026294503215518,145237709218,1798198038948,547203061275896807994572297112228279,311057201673539447808240220712296157625,148997968322,126769088193474859460,567164715057864448183450861143331271,1846523040200,1852427899338,121503641340619854283,1834710438353,306806014093868873628156406454549713856738529748,66797251107861335191704340107740,15478992077165023,1028742545615871454319074,1022249291701925692150244,15223485031092709,3070233959825051595825392325094,14682453367886312,1786386158057,14682447462109675,281811021314183953288591506789509632492,121467801659600867823,15474204284391920,15421421283807729,15623744308810228,125940452402005905910,148459786743,744514928639442165427915797643880244210234799951090451176727767535983890941,123125328636371276286,567179788232706566055266257458237951]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 482380939876300149772986901437768335227433553263471297730505223671160181196337401663453370651160266389923844141715384522289528688085804026491339829880715474333712713742738799782497521077115293383183402719860062216218442185408012508584020006476575375640383532871234013277290477878688590672190033289812708539925241344622742801035892768537093214179268527369569882296090431852274427119768226408142062666459360572201697164448682123905622415861938770678078239146042449710191180268284202820902151744354645048087817229689559822392459611478189290707554698611531910986034371189809042050083739602965198214910884569451734780459179283755642850107031573791767930044777348657011745651181129088225574172568650247999023139727245948212286198570727507774018526981499552491049407997608657141600933001583192907633244285826182070208570155065267160407737782617898283025275487802579236791546432372999089553979297111732324452682983562845560719269572901306067699577463737548035603057077370091332920611509163446727646520636999871507417306049602570301776810003428464175684806630991155594673513154883310627069519411513332856635271581825478471494611013980302443189886458488342260063516488824570818613244003676622105520115239671985251711464194736464422933863677750119617303855488799251202840399551741313724089691519841824817092094190233095429345484330944586822425707795624126640899997601718857519672389720228078644511397581686201407872365426529927968933940058570112009053612794938080826654524866136074175688176237075602895211733641671984470845116686770406106786416104544973434993512839537096625516809051468663220560483280307845517967645084767653408595150140382288654636950727633547288884282778973725575379524696805618171338405050480766978814649969464369917958969390315459460742913459509314012346041740588683827898287627898320090308572267428132052247007536049230637377492685665951669810341297407487690640468985108669132490658700406374764093975632235477531863831294015899907679479013135831886002648502199768681275309981727495901368779107669902205013061707952232311806783585455192477577472919998825281436187930728976773971246689016038110645701311982836371968789614035784415391115168298764827491912031590090252951394463786063692337935681699761453551061970041995041060047291842806025228688794676786533466800537178018650485146141399005240883136147111019253899611104000953356854054194412026933928845742323003619657646737915501052527023060808455511236932586719314310847287014261336725628574172795734245258304551199696863505128854231043918312671422010681474852217981014242184095465398738862878334083450235906958970290687725814821203480622615431533917001265428599968393536291454748093420894424536353973650596753338482141770785381534431033089454844790334841513619663161628673590628136301753456862555872359598037907423813278596930758548850721646833521517454828264474587207849881567930386956914075986855817493527743305531278203067410272366707306969893522999991303110066607366806360801440608960495506487097262844398990443038985569176039951730040240352623522468619709131117520282405971244931785642416928344574239639248417551645829193697387787219948315032665702832202638176484267116529252181356582564182669313586794636640139542814075200368755584477651016576034683928617052330397761097093642269085175364225124715915139501493455161442882119623038452193053714025770)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [126764729727234609665,4721985020816235739213540194724495856139,70581075010332554258768285504016,567179788214572678761046820105851420,147386044957,3693336544184603167,4615343940339763719919879950884,148995609128,122688934441,15025548778312238,148458738229,14928779943711288,122296565148254540345,127161046494980149843,1051739115552189626389076,8398524109233535368553402966,4406449951068604389518596624546099466840,126372767029025149529,4435693453753703026362570554606297911898,4479558951170266225448576537063611011676,27585295333006009325259093646643805,305740289611161949215212099532488086111,128386126751916298860,8451413137669663191098036847,124300726897,1041729071504341245629048,121503834854666343034,126764681347112178299,123918058929422537341,8451413137669733559842214526,127161042247548441220,3367337155829698736964179202693,90989004122520579011160741663113041916900956967560,3367337155239348876812875338377,4736606528769869814110629977566932472465,88066000728069408861265608118170708138271052141202,303082807363423605350829432214898610836,69235813985132034476676201386646,20402606746,1870148244123,41945271053836209382297112546185885,15122317612913310,69907439983678096490954147074722,3268289863133308068728265839267,70581075010332608579074835452583,225985960004830868458990729612585734824,20589403074207529472151292857833917951619998830137348777,15623750214062764,271179793743935201531046476141237637812,145237971638,120674974606304744120,69235813991036703948119510979261,303082726124846467286565897874597745342,4736615763168766612058005986942802563777,303082563865569638664074849975632401091,46935259005056291691348917409258768979621345560441043971487004086464418518,14730843690865367,86176731867,69235818830280045900932190638816,549169008486529847832570688017601259,14590089022247660,43893531317140859200334999466349294,303082401606292808860307489078749958896,281815078043705989663732045959830704882,15623756119839475,4736713942984869075854294350433337348852,76006292801014731719675900597689718104484476097271,115702014128148521194232,76006292801014731719675900597247140372899712733946,46710264571,281811021314183953288591506791925551868,1619379994803405900124469809627750985970999431715197711,148457952016,300614889263531903454988079865652624839596413722,14827588903342875,1045270882404120682926878,4377674729290289191532623603213304697638,36696158793412051756081438883673414190601000,38050785728366271037101402263578884196897587,300704310045651759818437364101932021663586685750,1038482426519775446143801,244597423605445758851427121000583959354,69927249525980883532012458185532,1798197318461,1785849221950,142011306832,1051739561584473791107921,14179337922351974,64578777929998067599363836842876,305741993452410899726924217510437196691,37484250259842012524943799266415510,1845984662424,1038482372476579113145241,1845986104218,1857798706075,2579132422782734257734509534039403179890805988987814,42269611266746657269405941041075112,117432079554097222569,1031663868564554741027754,271180036934751020713509114522490377132,1031694024579704590013359,36707436011432756142875011244777478044095408,2308641085631612934034811810755975228691380,36843219267795362675362925625846748806222788,99063206853,4391787066999378865508989894490392204234,91502756718602864931140991584341632781963547695409047832997634246808533,30506011840789485154589468643824600,1742373334908651827594289330113335296168922,64987088914085874998857036829659,3070233959825051595828614075356,8451637450077511537241461728,14836409692427233,744510897803251028614988903524469577813473853063636691294114344724626248676,162319967231715586452464183365311038989140243609192038783161322,67237149145334869059041965596307346540899144569839,311059554541992192645243296406311113716,1380982317247418530605922868942814500082522232424259498441282559]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 39164760852094711174170590199399548201120095838303296142328674646363938923945566236329842223612099030272603643391644212879961661051614816624706002424834662635936442922812529525869173871719853772290619589610664927144012371746696853865378316277371826770467299623431694798898316578758597325413022253340226021870747046682791235482244433033466472957865645477271388871393635981775137662644604544085376626415199517902253809201474769164358399047425261492563127852713261520421019492314333450578419578660589734919985635974424262809286556954909624533929554567312362803434741315020166287287119821422912971125766227826851661584771706738281928687966200326302521477672501074883128269325588472328417790980450615799465351340479079599679271462794924223059683738549788661828562358968991060353355102738395007341382080000762545627981630790930980961147342714353127736867129608863551751799616255859267536070363621641312498114173148715786186825102590198690310170504400468400436808796151624871209764761805943929982479941300199861746783279691294552608632164070625429880065841226899367563112347869361137270974574648090252010680477757922007673392377035370421664284278530862706726292884866525563772666363284915145069075500181169739404898470997502346167968688275714053300937443925120018784271715377030426586828436385488904682348073054779731552385024264766296434636648032919296846710837995834686053846143757105834229239739939001429156371811933631707850256931004719573279713547769029153020939696972490410438720494273923031898306739675582935522573243312343230946239620495527380660418151231253899965059822624478191638957833155256589572287820032112817519749849953283726980509066201045103658054578961421280242905941771968515325513475846424672303878350560458127288079677889096920462808952636700959172934525710568739707652315878484078755292280766760132638497479797728961094416193023151323500883193712492457203747461501029979866320957960284218706054680293607633415407279467957975240070465418603731705846386718860414671223765469259317276942966116608425617085367184862396386568997981775474788497038972601341446435737323944847911647118099986973607885861636858135744653556763200884446612095956700220014335403638815799580301254345227475866693643654535039374605781102668559859805671788370018568150495247405293088659266432450686517527010557638266206121794053474107241367840094824521985540367916763565216240315631503468512005430677678616347123087785309955257285124890606166138787473393424036119711823362827761946016263068402810641481900903012220173122752145335699300578146607171291816833570147376045316728381810597321591955360571024928512158231961007235499575413065548272487484315090481070908253847586634827469455750019231375850012251174434108637252215895012854476190731828237757639118688175752054853493535562878528622760558420725412373040532180903433053401146803466163818191764703795709726792132408592087635736394878079399328601642811095994988805902466879350229423254707251125827127020859702206018074422748563572854107918532946782077873129061355715244162281556278678923278289879277344423784162112030170825736490708815887885182189066236602260173837232102549914816185263557214271493562584723562531268443012183495283485813004759528563873931803591074331707409192953876204643743290364832921751857498639903815842190485877516603344626916300964608814488345872428630367039917276)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [233962301564917945434110957298710516840,316485544797274180443555514090550505876644370156726725043390645117387661708248070963363233494040552887767206075667823,2504638410930206115896554092240310257161585,4391785119888056914948629195554268747126,7879807271528807347859330427,11614021588820794455388740058543380800492321269014600631786605221257,779403673989005382328854440926159830301278270973784784040879525730854213040,111273696887646449669555,4391781874544064005652832688806975083963,36957490332997275141724112059820146973316543,7824279177666032034937673153,128386078372599272900,4391781874623292168167097026400519034316,36957490333646312249040965513386459014469073,8156659550091542019687159275,4510083166089605104242175311648628250094,4539326181996873253446059066974795830768,4553947689950507328048000944637879621105,4568569197904141402649942822300963411442,4583190705857775477251884699964047201779,110094114126036355356148,36707085047537403764556708177708918623016438,15276268031677943,14735224557114874,954805833154606615598590,283144549279841255679351079270186554879]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 994578255919145602951151514330130630444393527682573549981064004028657937820241873157153128568584401546113331707142065119241105887830702025595243501876642883404921700901963114812623279918437808961805522291468010629459973123393929232631702739533616790392428541724067877318822825718813019040872221666387293632868967584316637789950213271529122733537521671443299947232245204304531449325599426959225074019823723841739196008127502737400802924739092982063287753077081400099318912064090388422625665408521703717371266461333326935780298665188274539615760632044765786231530814638619502033775387330974862603050158460424796226573581245351915978401169135234220796130470622271377010336601096503041182097662798609314559946080331167288877657970453037779744876232911580156645105132583298732451712598796293239837783422983532805940539303561495324957483253631188697200509242060493210449978216580808805704879897744467960642031971325318534162998698466198302235221047102169319234074032268440625624135892457700653029732214362751532863809364495615472409163825638827101846034838384725127880880784725970604782576336055443449537337651970083511118537622305199063297362618220088785904124762869029195542387691649572698119924402763706003027355525913908791787323224373481171195169326721618515777420605486623229192175423309796935014371443742643222545823435396860402542937315557867308788969482638785989845337467317583623948638971273729102309573451173915637114503522228605907992741942592742869985707731760735156738261010467738254634451476911475167581469770222823919885546278682884294925279429631768631235181473599832775227533885733568689883945716017531248718981421280011489801422527264749439408905905677731525746037681765692947383776658197672663079136835157472641722798154611492378425075371955841455575902710753327060389757966528185887370241338124135323878945850308341984033917824118461551127119360667257098722183410659332472739006874081502192814497124623325504110240844067572985686293541149856814923769446474921365043184271799613337195513977894185967999812895969025113140632747447330966976520620194061378826831415603464593201755991918521253420106543473782850391660015307302365333421693167906884857826523571122716198435651498188049014800884294871504885473694991801290194252436543218238756227369044449303894657784816862246102655895176293648052863490450722241071127579451546179708607278061443050003158837213411314770216928020772542301158748270331294719355732755756965968690675667809304544001802797029868043765092632718352303697888093996874320403707731734080129909709731372666973630362232041834238581524504465551630230832472658564251885977325302086128843150765087264421636506691551847427745549717737302882051541530488966450370096323130086146982271320047936587092786948506671466059011823081326783149554611741934324430566037269687601000463852113107863670199125801081335762783681)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [9833197860365142662722582444608522269206364668666198791688,124314375698778887691,2308597880853466532602515460541891543832077,36957532869591214473665751888778700026648092,3961699507091521129016755230240,4337971620718603565688125330977,274454940333379726998607400,37971137029051781328765050830296617,123918058931033347628,303467979844908465599125041,69235813991036703948121926899250,8451637449356935600889206323,34400759434139228051697736707479092,3644650234838908657026756777525,3723878398533908730527935632950,36997363477330665144080504037938744,36997413008230420575052420924675641,212686865177129277677183714539995567674,38782482959815263049639250856089148,25962752021862809743218582783792701,3961659608259324778411347678782,2614616411533125878225601500735,4912437462133768681051288770112,4516285764802221305012859180609,3307908780684086572792720856644,2693854246634682870958395889223,3644650234838908665829292250696,3248480404358026903089244673609,3644650234838872628229737813578,3644650234838908665822849799755,3723878398533908756916214699597,4674761435005335321266385851982,4120135278462438794664872515151,3723878398533908756920509666897,4516285765982939033117443495506,4516266421989107470946063881811,4516285765982812925730270484052,4635142517454610866996138088021,4635142517454610866992379991638,4635142516864261006841076127319,4635142517454556817199781779033,3723878398533872701730916669018,4338039321449963725853593114203,3961620920271913868842934474332,3961659608259595000986596677213,3961659605898141536976525071966,4575694797429831507103957063263,4575714140242945341170752362080,4575714142308998702820923479649,27585315112239720600590357585598051,29856974738307892383682901658998372,11107018054345552226680508951688139331301643879,10527187777519456040206032219439163946605876840,36997383284371293782235699459921513,1762224019052,1774036620909,1810011362926,1810548299375,1834173503088,1869611308657,1881960846962,1894310385267,44947780779418154409083135273932404,44785719597174923942692205560665717,44461379309302662587322272380753526,44785977091124784314196519618745975,45434994447018386152554990564087416,45435113311025921607346067968169593,44461557650050641426996599906440826,352257994907962838021518780606034941563,578212002633638396551788109022762620,43486734183713736334517103643924093,38803245693227757678421519636638503999542910,2853094192764450890442919110687055995639423,356253467677403672176368504069425141377,146312369794,146312959619,5397653126802873961831221794437,44217990394058842542234905365321351,44218069622222537542325996582737545,44218049870799285927118155486926475,44218168734806821381909232891008653,7883151592712914041070687891,139866052244,139866314389,2836760639152245844196677129530331121489559,42269789607494636109080268566763161,138791327386,138792244891,138790278812,138791982749,138792113822,343618012935360884847644034714212701856,343625801717446971383782336996761867938,145238234788,145239283365,145239807654,145240069799,43893095480028267547037878207059625,43893293574614250444038526504081067,43893650181148394655126076870432429,45515688248320401180953658309940911,45516064608692549449367529447626417,142549751474,142551324339,43080907650892724086363831092516533,43081085991640702926038158618203831,144158791352,144160364217,43567685481380364176538565123380923,5437267208060006130627993769661,44542132587345121000604190248212159,44542568424457712653901311507502785,148459919042,148459853507,44867027501375695995801217406473927,44867086978116139380684467528079049,45029286778204909359192795416762059,140940973772,42594209048568778996280188279068366,142014453455,142011045584,42918648374063510722972253082228434,125503519517135869652,125539552712201344726,126296249811261003480,126332283006326478553,69235813992955435547764557420252,304718471399322379978114015802753807876628780766,124314472455802132191,127989809983096887008,8615846824533484254498002657,123125280256248846051,306680969643900299284082773380407430334061319909,306681002311007523753596387750067996978967582439,124710789224084608746,125539504332078913260,20718701016606833946124345307835436659950225722768987888,125539552713275217650,127125013299914675962,127989761602974455547,8533633080181671171888518909,118296880485785016063,121467801658526996225,119053577583770801923,119089610778836276997,120710959421247788806,36456603330169700518332240666495774925887241,36456607317853687880333414295604730815158027,120674974607915554573,120711007802981029647,2447292253284708053270517670192616173474352549959442,543652193074331871110774166021543700,2463369306589456000296122675194262613427158792640278,3049092192575986951805936803254530428999448,2967424424514961720574726897470906058250011,2989202495997901782236382872346539223783198,2880264941901751981802673360409854716843809,2308641085631612934034369088898206199453474,27422946905149826026989548906583845,304413576891686011279253352534727825192,3961699507091521096030601090858,281815159004980933183323050765439997739,281815159004980933183323050757386934060,2308629782568803804637782431802339120912173,281815159004980932740529128797250000686,281811264752620426047860531181550573359,40080557174451331428278888808519472,36186334530543126292342419812620082,25962128096456232452716146101065524,25962752021863695240988312292726582,25962752021863695186934120842270520,25962752021862809743218582783792954,25962752021863695240988311486994236,22554891247293665041364514097960766,38620203875945421084130078857467712,28234342353513698030934110197618498,28234342353514140914921465812195140,28234332417352386618296923287557958,26773998937976215624573411356120903,212686864880023669134136164101726902088,40729594281769365617581106337093450,281815078043705991434781679190300432206,779403795321929420965303165264967524356052854979074974616083028019633035088,3005520094411442905564027346306787143685970,2983742022928502843902371371431153978152788,3016409130152912936394855333744603726452566,2983762629694529639861422054052716298442584,366887292624202845604939561667837630298,3005541367739193020033206469144709516924764,3049097510705073143356518418895975847991134,2967408469316297797656129390274429104002913,362234994638955640049776236956856424292,343619473387689757902320179812118108007,3054520755248058044302753289776961766135658,356911753345538916631358250414921553773,2989207814126987973786964487987984642774896,3010985219048204716938492022647257755359091,348937034487164901942389065456498055030,1366734175297402195261932015607700364072824,4516284557057119418480484128634,212681753306747125441132805437084669821,10750206116544714448488429659591839153550268288,10750244229500660261384961928487635270782687105,9278111914186125189591546844328878103845934978,699389860109333570172621569175403847986777805692569076581723281284,281811994919366157507995793282596870025,113900803464655858482271010776978790750782097454304584068858685898543777160596036336326551,199138920914074981077034114235669564068797784889240,5027127198376538743491293420071306101114084260039956993950,659893331653958006471979160826178525357322985371863069931754395552,2447661063330048512720323292452462393105861654452130,19721992341941682805469672339437155862404489917459699624,528804409451703547040136027015583662,2381541227160701566647584386968103480880569019111345,271180036964486970131713954655714940850,1051738321682768973371322,69451851455214804730135746549693,3060266629551502294751243911869953183558701873013884552803284504647618,1200322533848503397653905543565075848527577961305216970,314843668570594936916518883328865733766395893712,568949567110239497726448377653204945,37676208563914238616042462607771064349071314,8478009210553279853588748245,565379863012743101186143503030163414,567164715056655078543100153860986840,7879802549162324478214117337,121467608145554380762,8151546701669182551683340252,8337787474496935696628675268062575897940900974667487090655,4601143073207005451210001302069521160160,69909257002875334939249959606242,8615847119681389467405228003,291121621600943313329662244648699140070,32453915548341664379848678221158375,2463651767751917338978543133861146590904469015336942,37676166691284854024909020172419562482014194,36711272118320581805234073728503995969935352,64551319513147369593760334845945,7965365632176601307259181051,294727530659368134573613321104687364525334304765,294727666776302586936353454073241758413459920894,2308641084900990620323822835560223750756351]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2444041752612996153000992984234244162181854620163749203521657433246359460241094328760055543106298711780503334774604968036442484209880620571048259555565579420110595420918706434408933392702406705254580914446438786740076168083229496430823470680906362915817429632441240653747689203277605968388978566528314241851784930418439715085034177175778990783431252748307496858264577595311464543296436994124694104252085447897916959485129939065470769724671558750789791801886112374042702946023781168281827757895583601623119034442550235229003552409266364665099046052323483795814143607850407108287925569265638794476278615411169246149597139696466876597228343730150196071029155037906524453853714509393155735738836339387517247150987183825356217536483484908035996861263928996941670980246559776092363115206822607558948635125357791050066109103261131323436264942380028811845073962456368622263502253243357948375040956911838091009181597563695350247125585585455909890707296132843660273244325639054072871718735853351495975909589040819303954374935963967986352497641237309974273381829071733528197622972383557832594286198885359157930687957894549113653237606755927042013374942995032362961954396476592883873256725269351861491397030035738801627416791063659580962653637729991263898579692678129361517710767473243785649911560217787976266928017631550013205558952588016982557828558507404241438757804167545736584823386530750538793702202937880216810434912566702948813015648749548513181254049820933767632362188416779859432546497377792569424292563501298132156712367175247827336705253241385241716880101062243906276812324425410532060064114285496269183981506046287376893120972399328579237489592946164898904088155959958765025249160218837419781421889051699310539978642532297576499826231225284281070114579087754779817935655510543933320272271580939996695803072376455043577452743623155946536333047708638355256328953384399768314546057948686452196429587610236225572614955970518975087979720092594895741473146100049319011779222950965688403968313674053968752979319038011116686703160341560994842823736663199862089670277689326341551924281421464409095287794723007885138718308062281792919182113425535042822272420825889375180960904209662080208453055464664977940820109996434986736383012628678684807479027040179975541555206664929181124554509258297096405793353690386914236056104103636022098722596042166534958710945747787789345296638841374759219251494370119283336705573772338375351748161798778482869472199482083007071114608707767039188476654594424634817637434558221214933229222809934244272593122738011405103581702822917720751096499448423484697452014979632447954896828959276477062775001851993659472728802095715484945088403770625097428166389353199239316466406729911197751477291026610338322574858652096370278038080109284197015761899986928637648972960405456669734490819577092921913342901655425595144393619083549425432089118223237103427357600618244611795049125617243872241592175396555053715366494935134816904853841682859018363355081807658233764599657709676923451846330721902271676839045914387551217782360770761366627437587341560591533478877029132136963804824355862278903274802150928873592503720583167674634757568657865493033005083177978971692798649038894475147517215720043962973347064224888244398319065904698359509390800490182955959018293140459754364702136688979222300255184021949557605195414044652995405274810455445229814485409355741234010110123208902245134852386326724592512356251165625986897886024211497568083723453137944350551553113701246466995070785550782972435428152575489032713909611855292116323467355823970544070895851683768736820188562510082324747847230613911363746090073128531068987017576745092534819369209388681499405864715866207685682049612486023914193449986901938163047958080891018334396041025495402506096983125379489905637528049035124232970059321298259457090608894168322501707815535512966)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2308641084900990619114897015945594576050176,1051739150345117590460418,8534839054684247048303482886,536331471165347983835383557687187464,104664517549140846507665607831056818354871584518591917190354968,346273872907291947653019630327359215841,233962301564954213651421278132505647350,1017796322570415821774348220733730021187127873902844159,33102714905885143372003351259257088,20581008925592790098432349174292162950700311183783729411,308362754104560010459568819593547421156228614030702903343905326141624139584167203140320341884213458614112149244077792121965868530526165494,20581015502350256088817641098981875265951014718755936759,300739710484288531277291737538220368965737847292,70580908382810644895949970020863]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 65485988166481359321623894014011228034508837676190901041556814026764619039606270647728654876762117816206330925233056215127413587721068823879591991895049917616758744500623788408158465187316174251526511268158666392265905151204240665594476582306969426950659537393688858572441061705618178403395631025586308432150035272049162063599536738809150622202315300142179805677112232332620426687755353083866655513733836263296964352620302991752093808971041873126346294128336880425488844392038661295725591737757847102331686326542046289186186659097999375668755509268272596957543590191899188523141236836933523022122503411744917899649071586022796519044156824947679102154143248521641386551759484980418677123690352713788287024698267340536279299868267709579630877275373943244052916069268810492692348342582607210668628064389273771568490590118756838048669980270172499688833078459384084414558495282391392113097571552560469826681816640660679883933830485455346901731273342601069582204282472306739316159527967746245410570735250224769822380211454706245903143002656173884382627623329876071130761511066630449941051066770504083413560094417161135923694195400653770713552947814931849938472748190232296328631853223531263897742647204951903592729142012828588753939104685509342771988507520392408402170485943610561716369164400535841752570035809314871393617437849808682834593205040505901534105099926051947646517645026992970662059410149438134826519790862553221340208656819941053454785098962085596776271437628027170943450684629871315175446340904562561619440827625994227982615656400065104622757394218094397277155424218660531430982305632980015477197327164758839133521869081147300080262541810167381238786834669728558776398705357109088175924387960629997629326790838520552057960840370764754784586016814681636095849485864443637442254177236757252281893666375645731576111153617561749524157872420719336243737409683637296368640474722207045454939054277018460125278848618680440989147609694237517837165589906473554879771068092546989645914368278100842633077239905495602876632226289616926801332442739159500072686676075428272566941023593471113478346491583232415538107146661559856118635995458377465526895942149177127052104953006427104804425231349731767650720675589045341924547314092605524702613271037650322613441627414046144790503622954456974783724891764916669602572337521434628519742568238768392275933443266989558318964129442688347347611100505058612822357298906305835269082894534059167091272030479573050993687105667817061363508326110200469851084180569811398203196247274412904233351447407643612052459214138751971681931624476026110016590272326675591300039303245883408785237603373398529078783087031766897974243976228205555479471261887383173278044161856540744513942129087698901634995778855554090307995338930208336895487889335879858151676383929811380267212715111059942195068992)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2529137504543194253900765099581183598892506882873862,40242687687381390667784776989448712,294729615913700310101699999030344873209300621835,212686864563100137711684613937781185036,317876188718921790901629088863432749535462857229,44217574414771062262949809348254223,2308629782568823617723482925987616550820368,8424816769656296485252340241,8478009210553350222332926484,388383271351148947654082749590533698475403208911329331158136494623,658560318515705160008296009703722559315198462221195809,112692685562221422453917425194896618833640752834509375247129126,4599141441807194467726730384687411337767,1404067682865635232410713504597366716720362813429361222193617450,22068053988433535958433386604141099,8369199393371902084001929772,2529138307680374873697477509778759247929756597983789,4601143073197098299838614790882188073518,529029348126754341461529853155187247,528967173823801500350312576574396977,124710547331526498867,21331672708349119126098409989711978563606769079442840124,5709426375457708534737918261311408079726877258,1916619180667096994185319697409893800614479,104664517549140846418391837670790804309001346279196181135694416,1041729107541934894619253,21332300052440252241552830420122078134414242550391872121,212686864563096509901100008930368526970,69909257002875335211928843459197,35992595757355259388912373816960181220776574,35988392737945799721885320467704800186833536,8507248038050211569595914884,8507248038050141200851737222,1051739150345126180395656,96069906937343759974831766381467940343147117207918697803508998408870551,29856974723800044138110248872811160,37484279947431151083997409745246876,124710595710038121120,567245862637950685594807562069449390,1404269138608434763551955130129991499548420784681213782790216391,2504629105766209310339425597183171434552009,578212200710090492046454340799437734,36997363477330665144080502691765161,2532094851809447570776728024234169880230808200126468537731689578802650516277469112249640819431030654935103802672263830451,231048006853149515557607453919920631913760340719508493682506643683725440771585817796737863067474881,169752217435575359644756891155406678280929964568367210699723,38687945808396337934290738552316942659001293,558077341935084575716324449880415185,11391492407305896442882764830329341367921089474029659288993743870940,38067225435891838160488710591369944214871006,2529435343838980828006597563374796080754288570244067,5709426375457708534737918261311408079727107045,62070716105625425371299811676401591711672350064236657241342802387591955161876182737282417857581390823,37731153544924371999122801016178158746356655393058416563510354228246421640568576270768452811127102098108150029299,68560266232704719419555097451511,127019781237981875441343735222282422441212470129825800249503193238129478817092055496228976557361815310848596991]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1801360286942506643128229620743140414465787730033128566114788910966972497261930527705175971909777485131319690242390862626365868276628717388610731210919293713669057540786648067977009085964572578271371542210184266925844486471249760082610103645811606063910114595874100211326787347700147266195903040989868214778617543306046381278816285720854324022002594985498652026111110980272719415617906686926572067013058665306657477363874652862520057600414747679408158315315870751730760287783338201511544771618134342548735206129890864059566919230730577635283404249284403534456321339980766490641336958362853666204258565537208128883369817171203148783782652127315614151731722317915444399915716174776304516204780983963013196875486848633506447576437229790548051469482385269025162054724917715997606657464224701416394107196567239775242024159064029585549804359565058183299953422709914874688646608970431676898491570802183930697529777537933643404951521949419994028815888138798487357833894350553184654888248160704914096817225728585622385065389105416810974014255879531737640793174191527415149851023129635605811513500184423574930424522251793210255258005724558292460661168089708342927476009764736659541410492818507972459384699554393370415971876343755737395073961466863588672999921786250481120569715974474999377008114100936233965702332103929964851743063649633705812446765298165272512675451792829743289726592605043245019736419154674372742604733153089748303812179953678102090103404508295553429699798981294786760571289560527219456096420964403794214124039637619529797715782948443259445946767331396041180046651953761530421124869332076041465122646447644174277813596015605633870777819444079515604073894983574394256656259758380542258308422545113616429131939318525784205112024127650453771305964132095803143371414714144656532435556798632109896752172863175409947677531270234190721353015688227727301275455111247392342678026651166504900967340181020061672405064203709503946220456560294891982846852960587751491650141135353992950527648673642544740209794873146863424657960530458434588819062676778492158658627898090692401869282540396085401722441460257922379087342449770221535346441711218921606629878931806120693937380289335959032085677903202860098687258417785614516797166333553041328068190385352481723326966815899476939960499842635150035407718507903145691498381563324332184633156902956225104305139905443231207174463371954233667841390395835686004143193917795298197070274086977329251135763510360049323475666037214700971928372055099315517058963229620008632112914093758821181023468983548466963147698391618149839597432238950051815887372382892581631230727809521954312123750596118718698060704378620214140765172122617527438806937807916114502278808114997146465974566063799771178667255292848477097103706210943515959772127122192584706952065853083529629574595423857798928129341601451654374412045893345275280381947985995184955103350191574065694932679900351811752691099073543556750373414048983226003650551136389683817471203974564859796230197808903949575538682)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [7871567611459873001557228242113806001822019005800850103490,2529138307647707766473007996164389587363111691721923,308768000409546273543840592496211931698878586088,30506011845625926320801134388354281,2592645885283025596789679687326294412154264068411579667731576444451672719203836009742341945985880998070014853733400288490,22068054025910384210657657361931509,28559851377683448706738260313906426,364890610667323539171432352405479234811,169752217435575359644756891155406678280929964568367210700032,8315993670584956700441746690,43893660031469478900555529853541636,233962301564954213651349202958898175237,233962301564917945138746883735559314694,38803245693227757678420338756772017273740551,2579199332930313723220122694650133339585197314055480,613662988083073577086339528817298108046023111469800773,21238955092238545688901055998576987528079920572538970490491566960333393215847144712943504798559945817550100192738708929224096,68632568363607151034571367498830710824143662854252935969173510940261285082074528272433594700465806764,1425322148787144018194247276464887249551611570833319905356364178870514330406028129528065573359417405679365311603924564662192082886143]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 28006993490791921439384212554540082374323761150191474629757476475980970969738360192413986549613505124832127428358082777124186965379991063299050311744790252334522496573595174708923707266156670231316872880553953346997526040234240823840435111530858339750616242935566787320633498571931622393705718609353819973259031092729919525903033160277432739224091864429818768998113584637088186659597766272618027928671796240042073257391232930565889212359074282994121425823472184744888820113937167972359574263626776155503361916603320109558160096328071806920775894244428075344947733065282614435835449395208449832745925038128939693828426129414540570799152060695407702261994385320026530649708557260987834498503995826278437380768382606006053726981795375366467091792197915140463017484056739681463372992507320011238202265463015918635530642395891715655023400769515326212377781904131507342288501200098242570970752838903157902999075753785349887016968165078012097168458576465566605909884885689495402276416386951748261776859092159965096579863896116817083810912556147218249233147200973375859370279333845048678879280622462239566761839661648861516132001502470979251567539242220902718649336398766794584676873195664340621875498606449144998817695426173808508303847204392221440692599435491807817059121060714703932721126941066093517880498304757241089186910550340090225224362864433729547841635808852346294624500979644999558059402090102745419324004940885309667858023476838449262806347038933266311398734653298021846777091817573802645162626238332027728001128880875959583854319624466077988591254787942747423274600256856296270015908415936248259003224675866588767203615307651889192668063173376785024355357481687296239371819922248565589752126566815393566526711727515279692850093635064119677225632993688753201050030051913474269906239604264781103417310999378885268923665082924611669000095304344523967341586205735937894279187594069415326647220679906783982803472911566536278493840998201344384749662252848588795200841243175207248517980215688255939355716759504101048087048009967171778778996509597889525381631843414775966181834525286672237049825124135725557745461336410864520888605138514442001597609043366897238558661148974028789167726921001902291424968269711925779337401236678511834334365875540636042274087959145502315429906050762833544666193070078877062513258402939697840097196450862669576994694368175987018682425940889625977437064327380765270297163293970713765051328746747815857412983819137614414482000925943790464513548942663579098991799623660272335524720033313176618909866019009305168441741136485396462082816041815228284995292841766935505335651768444531803550398404597343298167278360504801207750194261569526708354148113466672646841725858656590309484154566423651206027890929992391115745619205121712099466140511207108818201391742970064992301526693223476939315518983275183907584588265218041058153184858018215413813922474544387098070989670724)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [27098418445551757512288463173426691,316485093418338085545615196206822684093416231195256717100716273396766827525139316426111055065776482026825965623156303,233962301564946960096539601573296217684,29856974740725743986883362989514325,6969751784849559591374207327059722608523394652138310448315868593561178,5199502925362045989410672746075,24665990914442893041162545829457291687306370652,111085747517962432178375463102555456231118549840726582411828829,24309189865680230929183419113632514297436151390,64551319513147369593760334847583,7880733741073656191928868448,985574056089770304439594279225908591337059,536106195751264281188677644730867303,22068222385755726752126079846456936,362234994718233369408034506071582580331,2463369306513232750105832442453505226757634267389548,281811021314183953288591506789241200237,34400759436557670040780546606636656,8151539913789796376506343026,36707063115356602951859854686460380541197939,36707063115356602951859854686460380541197940,359572968685790736892893469039371951734,366887292782708737477606301156369899128,2967429076082324603288062675563905038327417,302790669853554606822481183407379180788742463179,5787361725185962923444386732569228795352118230907041455823,757343214718162339792506092133307110483648857649290962,317867902244478330172398832519661052210325757657,568949567130793450269223302164750226,578199039156478248738738522048012179,578199039156478248756772711766794140,9144400001793235046122191244657970749312868256,111292573170043260181989153629110097723158288897654837595021220,8615833542823565050775150502,29856974723800339790458177231265703,302790409756201349773060059964313515115591868329,4686210230531451632411077845423981412209818381626459106073375444271974480737025620865191661197001464497603941626223437216923885487,2529435344557651205417638598729455035971168517595058,87863363079829078194090757568689190686260791954784183690430398345617333,36997383284371293782235707244552119,4331966777151479587148907540714623180730,305741019896759596738906630199072661440,20721134342739961807856332660203071829789325905876852682,123125231877737226187,658573107011887293368511523666604914882548658544058317,2521395088601176248318687021396449200154801662074838,212686864563100137711684613937781186519,4685670560904379459737768995808772840690945175251920642239804879434885305150491193459420578828180799848924526659072046193598111707,38802204917687013895478422843031132371427305,362235156680357439315000180267274346474,11579178916043575896161063061626552338537225795827812801963113357297,112499027213612539148865537311619870253998108058247081351618546,8369199392813455730207989748,8533844848983805534307459062,8451637450077722649916710909,43081105785381228816762407516381183]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 59357824789518057893805888977010368178743181116023788712489580913631370075654986061340500773037669635141149960748725308517534481492742997790480819104924388071006030732045503256544258841336038070469238773287129921961379045588163881780670384668892731260066215579172412834916444784932336276716054818445805679054630844122327038628937569435075166847157972948245382963101653439108645186166633070394473328445086089656677945120144073551057183939288030882565873963952730573151164274952354399849466601565555983274757275008167955428641300743090574171654975151859434801768111196620953902300915504857102209451055745982198982943431774964256741716086136066638576752615160079638089097757311171608171301253000029946779183291767343614112839323503937157533982573148408591944063289273374752483387665177744325325328752475356308497716247628840113524904902397030939592900252462659495353529937546846928040875321519999173058200553733600481289977374333554931334214115567637668982480164706721096159176595197170006382720530687652952710086138462217757197629339693248436173222276320670853303173646142800003597200577129429844631215414829556449564120586548122091633611343583424583328624582920011550013889473386780368422324588992645486285477161848048632906329741554871998717230936808013915799585384445263573733813967895551763914821262578020926268756344928331104178526034276728071343479374685590731195776151146477750903507107119771749086829284407310757277263283687041645098952376735162322586645009726965748378986865043037775626605527644877912550518144033098673859537438955360707737350581813519527328777819843213316127553796609743042957716315791444333267150817851853488474813005474809276734164969210251488712748790796232533013707579060038123404607188025087722610654606368820008741316402861609298973112779217528909452254248569505111050589979978695822312413686186927491014905959258503215237427261827013660271712459948517479501004288012443940785700421776599537586751962819475456946329861948074323877349836899147579805777174803897680929819092304462703286426189427987757699977000869020465939040786193469535475397057421334306620232825391621079920879771545342643141209533125356746430475562430790270688379190453837307473071547888138690888259883864136572592191262604682451018344323866996481049315980653963867619808111506872063524151626005056757279820611478379966782682893168784896828218734452904907799680887970300477348908418708765754751751351207622516317188143664619500024784364444087969971570948751607219638565898702035618965997141143155598443849612359242947887865818661269920135657952351589529583293080768543597670484009959519409780806375542851290790244402249306082068323330560136811009989355375000532578040802683370901102887063948177492121742940702453990785839229466795583536061223040496792771138406595062826770979559832068887533536083310815936591414486375516694422364144221859618095034092815371977822940799542244972953264987772352811746195173239435720479681358690437711800490042609108691740739720757046010254346873271485618881830110016294307168102121737720)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [94768242700,21128776455212704648241279688700707174209080691231531125,571981269641647883268741509681636127905078754654047498139366188511954809775762019027485300638107172438136270520089707746009456,69907498015659915682935819313525,69235817621356081910089396625785,70580937397031036222988394537341,70580937397474190655024633323903,22068054008985422736050649892790656,271177440806128793928224904897704501633,227086119949183062808325560196907311046901635624083460681573807446917047493004,3375843485961997178385569942722997624419683077789959526135619455442116019036882477353378195,212686864563096509901100008930368528797,5296942206232921503295597444269240032898096863422322581922,2601955165062323507642427476922140243670494874557559441654249644146908256873997304974891282999582216824106214813445110375933832768468048519620,2601955165062323507642427476922140243670494874657728652235905897665319483952464823546042388758285011528922783432841964564924258299707893326335]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8775710506400054129878316030740284868226786279525667741625536603388909369525741185708014404087280315454721890937887638832870284076523641221889557636807113040100014834414744860751938329309969847811948515344220653313571976129604378404988304237979570649833483318098374032107576057147892526580545962651243114694641999780406345283345081617856998481074383907472757709442370526786511760249586192333462920993973023818158356367833740875178001180685177242650501779970872123646448067990236500361744970470849925763148497918604870543922706306850309541807490122758745888973518186555555161215581001031889573798195828679829984642672641177420914151935112090332785714820345850953690115476469385355560642812886209466605857826788375166824773963719412949835124147146091516184177153459349708145677985534420429477029947140822431202580634209962064342402677245030285399055678379861059413267585331569047450852641279588051634436401740863000174549628112342598071860137149066664126324733783942230394074822685161439005025455849956881186025422863432953470922135799250967712041785544038236724373468843029352596620114264545606376943376783963358228641415211126847132573666059171841647977300301363409616693688535388961656214590984433233666121391545307524523071820281177682925820478227041784104921325957122657796344446852153162711905814562356898309741811668137699834504315300126169698362142699643463878291894650197932131024185715579166915762048846933971771830924461050508177905217999572102856009782438070673294185222165575219430604302650677703862608088752259797995856237571261080998317341698775391127239395422820214548613435828012950333714401785497111486071689372843211065766585880939506652004816547532746242234898867280893527591814679516314547036438558926293564999749305328939983569389468020042508310842991325266952125630161217417609656130468747866471887625453775234284666404849960718983712682986138415886882817781499465743362384827046400802479855499183275485586600072643322097242385586717715787295329104762177045589857431255833847323328339421469582404536937862059025219023163696864654044792338435879330606968220417446596960416734636805745239431998405085442838045175183644879360441035512764338708835716975373534240219541812775801780818223811708725911203839248544694856723507148837599017397691840436184246343709274519568820941166680398811685874651459677918311487330073148414745546416357803874901707608635216420783215056303584081138313815498921479830634848280208319676718288180647602580442772606039698284043772495485102245031918937018132292891765533078891255946991617809867497740399957626713296475968859144536807467135818876003068990596665149747858249439946771394941072924220229168023200349723873072623669330715356432097938102110860156677117225155143616369603297317241630872897108536618981937785638051225034776364601504581974030)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [70580937397621764607614309736978,5496745160676468170803675406867,271177359656683338692977124710313370132,22068044119972218018168023154041367,4732928873749772674082656818009754431714854750068657723860253404042958412514364268009240147397057851687642398260375037150274626216,24442983462457586809747188646730808072246567593,302790409756199321462746027604720534849541218997,171016477228976841759180617838366397257465014100664,85374812417503805733884641100555489375874628401213484415984317,302790409756199321462746027604720534849541219009,212681753306744706851605794430038614725,699390463299599408900692166252088106855891535895241379936958030535,50956115426719414766926802960424870823369547724704499546839402837329014948444087002,2463369306545899857330242542199544106758859063927515,960866083157786908860118726081225886270143510274712286,395699163584813780756534679363022050802901867228930650886557294211512493793909837767402,38802234160702921163622904360303588893795051,3241577686449367679259173661438700964543116383223420421502962104236529376866537493028250355,1782070605671384283737543426035416886789950427101496558553202993198556201649288991514784828169618825972,3010979238090596686882192772780941244441333,111085526832618237363735417769863255645050247288905900257190648,3049090863185741794790090728813299284124409,306806014093868873568729236397474122205207634845,37484091780545179706202213289534440,323754181846391095693017179995527235970925006601501680983694666888042092389762169535286024451539878751100202639683760399945209324297626601,15239491536337585176110838386017808691578932787347586069318073545516717003644798772209,32453915545923812704590622852654066,567164715066326928920753265366279155,32453915510864815857366645963203572,896880537664734334591401282677104098582374243463259879043533022197,1929716103876630211005287939255824865979478880437099946572062703841722318275923149784649269540007551992,2814918762210033680031198650955681013375994,699388052475694232569140140425267510746484026752545775350576161791]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 13640243857305283558679130989286715054548927946498209142127118969246618678811438962929306098079412436099461701962817892825143480992141412045571671964266805941123559219688703806572016867733306211490853278374357183815144008858934538719981004848097276615573090092697913407116828791134809305246781424578279771521265603355559779144630136454186785885801023810039073001441366119292601317253351207598147090050965018545342225918985323549993169881719866617994892541056017461436241087671102853062363165963083267902291734096208661199355042161066308684971997299277999129344774630183502558968562271450618791682177497325772100660835436373815794840323109115035588715411024315625836191383431948559294563277371901903190218791268162723482172208129795582489451463383938128412688760902851507703290506208233983571572926516631520083582973228529358414358921948217975404866034449783429690980424655221519464728981319313332512119940728977869341102752240990282774746570587075440079645278342023364419091983365278072489089204214834618356174325943285306980968158021286237596895411364134304899091505905519260007006766794754964203042208363450846006019845967875635221916928380021171714939370041430300220086990202866724430179407529073055137404043677391158320731348761806414334530754512311247378260190275478027050550506215851240247118436923318801384053992187615013676439686122579132926984365573530538874255787901456687506043043513804969575307232090957565524662526177359251555227748063773979806073415134796673687108246152256473879099930818419072450347435998706170313301867938264494473314449762383322390027145166234133464130799032741516740867528526402123889202726904009147947938623301929170386893579920037930158152299402832479213350900518439926549503270554322411541550020276803711172897465860519220285799218099575034686526483005190334127585202251890327934504166175999306193976774338897140730692106477718791352637799218048965891847235617689760208700974692065661590162368605277333846753864840843914286414865420782725362881061617789402350945193204570188580630755491764888981411246008148461394727649927734536811627807867875853489599307473027944741384803624868597356289167071009259341860182856042434729620059612882214010321172673062113863864048091203831783233024637535392097573871552631813912194778396485858410541586374892752911635290896098488054845346628452785259365264111198137318445227147166488562554124882036180261842704318254571973452192741426896118664202329015017376780009778437364542388207059002241345945346153826840312952119198632634148602849676565693367177332605488098446110949870115357571522833294636601448242115299806676379411404098416394732066292683665537522120686390099940934634252057405436237209950707800358616941586454930849538880670051667153147188806127745434160504060397981600464308517134223566494864476901727551198268666468302598872038130531037217204964626079228030292578271696564065958322)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [80553924677041616943078183348073366783196692958853518541104130,15100468696083334808849116681779845868161427033088827632533957779674068986397387612088205046931476506059795,1416320135957923874115658530639373281331596082391547805384873768012496723743161574109104932851961520728299263043795910861016613041795461715715502874141735,29856974723800339592255804840256568,74910434220073885225934301346853932751276954035431,172477532835062244841323091621024278457308290491637,9833215819299001724662858401017272291538630223804027381116,372865897680736330224403075437774972286,528804429267223776993679060678845823,308768962809821606156657475602095009107030418819,68633069144492316814301263507613570087872892775903515706756841466356085045757126844388530722763449764,278528698444983048936386164960526919634233674670891431992698334159713117064290500365526505,2652194257685635855917196738523359117073817654079501770617637479672767647758562800368324544915621676177465451908110615453983189555749446591999]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 18281090076550679630572359364820396939284439910506388263488227490298296490303138316891106130991353306240442909486180682231949133897756425795735049044121448077590228966767204927920660485828667008982908504295566875068331958902493996556605617088196586705891899680893087784038566223443088637698761529700959259461427849543877319367011876619016767063065133410712809681543850250512891641259018811913685812727971781900475761190814839311384214521222273923385578425423398164293137483714706320398643579108914235227953620774311566772659301446164750548320339371820170619338038729763635027498826156758602581366615462999685552180826460345015756203752701160200612757669984670936425497969420422699842952412362203338641639356410910142398002215952083429645464745032273318614291222510538894968847423647661894209036710039341595512873255682721633516718996163792915903974588652867193476677144075552738051658780046716804369463090247899112424892916852715607965824644228256084865337453569728422776552978734931774123578345978905979861615212626188815708106910017760402637012868738392965101346826747932128265493483949357847243945840167730266841695824336642871844773896988881857271419559050026149280365721421435559498823761729824119361194729496302441404234687440353098291992292610895173091444605868680499594267783486880048049308598858748276680879592135334173293274743507012799981485239169044765687696542197711841056888486199511769940084234348740424100083232456329148149311976376677958813472650554086312075879824104919986970959813938188587516696165432561880412153611613888550558688253537961308178245518657029954109860844229168721864032292973195461234969195018308354106255952733761345192652953971085139635566102309530688585011708445707391004161674218734690052204872664613453277790775441141680031526552160077890742843012890905683378874776409915007420960647984521185117843008656826230230454228685285961461452182164453324188368715194799481980603217895636302991425937224939101183054899678991676593694261491557192042275357485558458434720892709192833827371409710108226391202373704392911696951372281722977188913362531568307645435805889750690489546946875200387833064692813398615232285711587256434149101835491733746828263161034998243598535730115351631080810355638724352266921372174449654146288928331227180831725847241590094186356701491320343819535752794915907299963158178593381991575348211182775102505372983048212242328454112395398201464407903032024048729140348874390821573729347765667765995336067147594709566001682120311984597765782029388556290558339219759670492914043659803468715975726492611709286526667938237127077646514593458008979740720055691239168351820194757494554214200700295553349650357008072829069551193803425455941061262945964483905202123339707389844274236421910096451594259291905615896797350011378373575116593258593920411643271635311265308)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [22068044119972218288386199819527684,37971137020589743637643367998432872,4685670560934669752452277515529355855955271653735337613479943272695502718269486987348115110033715584241010728942877148863986247649,28162508964824427915683441280984007790276337028552411391049017206871861227,313854148213452319380735181063779210012899452910,69365643598351680164422605486859079398466174599413014000185584699044435454605427199077056535392976179041062206635692369919]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1505719786192441236851772043433126037785752648697235652134857220143652923892213581926723326287157394751176002616219960224413584808480245835635536430205796180818415193645882475313290753798284175275872987983806645771541100149994743105659535027942202516338003481832750737934230969945567478569030359980344538399862907470431900722166975854741039896193838925546750868714745308296584524906340049272670502628330981889911518913817689506671115010190741534370054690342404455810625978919168703565225959229892700336119682042283191057169433992466377311431201739202973248761682967545903963831773137048809667610377083235486450291641325109866917283980372547366300230727457416879949198583968314805641087437511058513292904716962902953316174671729300366846733802368254953874359760140182282986580721812420485959680596443629455483602157356982538014815005772724659163712929731763980881219226381370763491149692553643395694036427654106991088517553989305275306709094064845329170198484867742976454431262617514918339583057726422294099172484702105604084160945796903093748144233705166891822126766887869657754898923910091699953483272562782379425764028951998651652727425598037858264940319274140945847821459351040974943106003140549786683832249153367790890779294896193236841223832738015025885284163075815010346577642424592983629655934999704643865626089244648101939579611993850950995748027273539545846242500478803373998113341085932405989773875172894668874907604890304247392345783914176601223094766624982343010354912406290403064723762079775951287845577380423142015403019831306051004069661317653003758440979478963734300293005028048911865376990211760471993718792975959716232117579217985641432401521528649623180635834117248155406958096116360402855119723699481273738754761602676043891028907226484719178825281809187933831846944827658335150818164254174342761783144329616601596671046971393079265249905636004810080201343405501852782737166622497628490667000147624587192104240008886565545862884413385561725724753244326230012902324317374161001081419635090142089468866861665367521509082840904062281486654490095909322495900004438208582182350866752650775323267584886141938124083349173873040931140344450520993807174785698573144310797416418942136892214361845806030385128665284336166973572424411625034865473951901427523864876065918791207783013793985667089649011000949022969335105139716190757217861099366823750558705202298188091163396993328008149586554107127157496659599560498636911466430462604623864106196373785063078719943986478755401606105231022423530400198583814474426034818431456373125603875920044548682138937838533767441787903463977981909851032818634085261614142348325457088437490764909259428037737342216096341758088464679421592334507713270470633642123441927143963439544049028436986409527672142745385006940423982624064280629339995853031748)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [80390663881311664796666471794736194827880965712006,120309333018770788673439553267944401074,2463369306513232750105832442453505226757634267392179,13364845814587690340936718302864637510997961252926511753401,578199712603116866558250497722919129,2814898161285816289026058168223756855519525,35977482434556397132400526019354019118557488,69821932329302720125578797568559097644662933917730407487715599183318493447194570723059546048999201037509085484291287263690,8615837084598515163938793931,310820877789682152272845858932537176506554001868,2510084923373220425679951425082609582057933,70971840478138296606909948640936724649661804666864170332745697380568419988818688468562880754663941583986590879513537784274,2592645885283025596787492436601512394876364385757746357130719568662459707679711833831366873904727052005502007138207246807,8113157971810605903526664248559214679688897561112420335404300933020841612064517009228814488966138831490669788442765807,8634003241219195425613977809882988074674795364593885458546242436458214746731495761998446821022898810117582402189634044,302790159308379214832701655982030622035529542143]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2425907560513005408101943117362984767148310174051824443221687806673862365097007931108060102766081763647085477816430701887778889474831677913670566075925949172623390182751384544488920526437763036518409548189026817834830838221917837243655024808406610283636047468440466315147371096916349936286003628319341390391101556903383635736276662746303770231797307773941560505399759366295227481037843255075179447491352654298748303060380289004794710610614393012020823780358958366867602006232517092936035870324447225023011118151777434029623370509039410290461418714719173657089180236859521238515121376451038983951581489014168942599865052170394565040176542149840645031239537197970451141352720668800580317668155624938808250454482863613828728057232294965540347052847713964353239456096895762475988071413164833543484281137281399007518493171515095401280157549740683776794920183758029005429454271806779057906673587914037237095543365390007255630453636224872208812840481081503578525836174258113037493812518666443663491113199558015915329010384081829178102555950516727142973769208826938622117320763282484587087818326978206588516633301427975910241006836298877765553183723165882459438716177160404311630793211953360684562822903300792247203896992216452929788525368760477176473852814016367342708129132363813628102721511880545288695660422532877048650826299995997959573617069394564668930023335221073910744246953385224472139459647435694115649095778964956796509309377044922042670825223577155153622415753623959453833545493543607702106034280073383578977589410094205174036300522117618756341553252507329778477073554123271230780301124680789341080019044827749671277014825447365305192036069986077214484352190917759563713316747442425738062630054155202652344915490710068096165308819210034650811062764161620051840471982577834501078555756002356070112970496480031566700889434480702017882271100680049755403013842597646219200699313475217877537148661621989798959135475449338965938206130021253335680351726275997075650734404823586044509747082013151968705716664012622321298262703813380109196831503891787095312658566253033455420289958468383096281713421972435689235400707394391186191464053341253602221736898909805472768781700142925398186751379095610409347408568466329353786424103466675820161931829787361372236515745663505325067219469972576249009139366069317174167239244206309303520299656027108928903364959151097227300912876360042470538913162751501274548277713996877371902844837181714359674788235089623813628829642780321956884852338167560001932265385619360012129000902741460497829207173547636471582745383136564060726352888188734705326290494120315144465076141305059017149243827828111917706973983401143652472115934103615288116762907948921854376195531749429996292694175070718921569824285359698393735578787116076261770593322494149567097337652411088250397962113482352837232572172004041039481950176447715146784223208855897653553)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [24309140885626566414948164072607541318466513430,25077361310347224867969864266652093644995679014496881513126627982367234957760917843293901480691438861798578449463929963490125635397986846,71879662700903225407960857724844029533023370737622373271968226256895491679106218699453118149599567021517381788225643850271,581401317196910879846321695591681560405791739017466731389305700278482047597144869756993646709373738958661906515962957633006112,1439645311745662626605778856340455499697289947592192320012153959513195889273387693745875239014280164281863979888302800018821094348424971774992438941297186,38633434255168223333204980005715659679372098534577235974208529467378763125627357962171758442067603525406889716266,8523185098791835952829443009601334160848008597895701389792637861258773654249159857153844197181034984877813760966896173,8577362857311878361746326689739031629829993239392591378961066764689611521684968521744538813281501743883922874453568046,202841655287133540734014032556465833912571944860535671034523184050323084477629229360280252603761509448538223610775273530960889622933255858737,165362955629878604002873106333424352562295722516100864387636,2463368503615610914025252852891290871146131002337849,35536663516926800193920150494358082,4391781955832158745288043059783068133956,300738741176666288055924442641004359240850188869,1312281020086024711741026721550462616873542,3307912407904249249048401259079,9813313462074177831624325170201833363219524168,850799778424018504806421792853970044975856381442607846683388193354,126764632968600562251,4536115777825355249546074106445,26773998929513734887185240662583887,2923821084786264716932543426334345320835665,1017796328190263517451947214265233930009062609401260627,24621389435347596529836554104179475899935205973,32453915541088109462127916481751638,4823762508580990610192659829034271611326139656248521946092410007988024791767651507397199732245770562541737626096857818424301169241,583287600305674964721934190460553186609280985878781936563410424618715866836439003255637447334342083903142138682904502924847711,71879662700903372198596710837453284908455849501094498887661257594495900990961135155823489949279624075629852731307869710948,71879662700903225407960857724844029533023370737622373325894703216364100351599144292184701240056389332264054852679094086249,4823762508560814322499177916374481701349525561335748011632520169400416640875830616954247745915400030095147492521545884741593574000,20048242619462265095868817140880214923175812755938716274,212686865177129277234371778177322166899,4823762508591078758699046946709194149690643224848865245057158347511436417008882644485779589297746474746827717983834237844806806133,4762839590477086539975267318148224249449775384607906386477823194851378650755352099552051793685860913759611108121751185841237109366,20048215946388263435656073983938476744838397737595677312,71887843543342032521951158961817123960513833267601213335125098729249395653383752055948833804656287933994324485496499186307,1457892761072045695462811118371864880348609062401458088923329483241098257677301237374097464008473890934620896275775589671168751540090064963573894202108554,70581019604872646355987730377355,2652184038201860653734901781963803160521708945781339628140502689268829258343354593237248961788891424441525544274695260082263767469098446990052,21724403329506038267346685995291529665293141618245809475201749049285991307607998057704293312684803550659533333343035486976499874233244499235154672,29856974723799454256633254908504846,39516262470129968996877842172968201960664292176379644241688058228100322773057753442496226121231848629805468698017365895948906214304624,588904074485822681120329241407133862530069168803726319179969121300199817250049510860966030759332347860650348359730763376208758,212686864880023667805880516603068525546,39516262470129968996877842172968201413784828793178513356710276725246168381133484379375172960748341798825584861641943859495095458966520,2651891483896256151735691551008206986808928838927802528722981338755707778939026985134794983893857214229596129019484163924964165921448105454591]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2213738563777450291936215784323499141294634894716713070866847195548054131734136004291087552294916194950359127103514538044496403233158389201427573927110113809471026728509797429829026228274796931118543709159451787306406112877369978109961570638886525356133790586163749482446439116225135681321329566866651893491189179801979510320073154835749840402817195788647969114593908144057743499675835158419213632128166022281357275535302870093762788936030005721591473267191258964989621840580310958167602656419138425801756529203431984383610431218879699658968862284927084499787479661655357276320042358563985316472603914287180361151842648794920447738401947148733010682516130373172435676724827012693178183113537922157214093780626673725720956640314573695866699810890744617597465601506856298244260724561174277069062668491251472158643620120322908638479910488253908516170091113494210189764902899683207502806074258516614347320505556705212746845585791653479496883948369492572055405405205502117511337516642301659216145788491107218097518225365892646733445024864873756898502652302991701544897435078057235660986719388746557431023312559588570767712293349237382236362776158956058104971275931060780163044557619791019745884487386563505024556111452001923997360911963168948494424141758043026693305121341951314505073602229080680024174926832769514902450039226750109081006941383703227794091252702670812987266881635960280459582432137882955873072803960237054726318153579052993804820948115952747739215519612271275696951797999200801990221861884069437604458508035899707582648066470189600888344852969337717248970206371545031911733930228790935950355109415063193207377707630745321658162746849417222884097199809639103061847196447282666507111195863831280850442877881201866952618890245627982899812856081011861008952671595641282400504676782238607380804201936097951308140432714517284377945491452323287511848517485558567232613095630836847293945047413181711452737469264587126930055527906005017876392750477089196618284781328076914742907775838281723081902572951425741583697923276413592201973905247118264360093133800918907020379774499516255265184136776360801712199595861683157411288961843825508573355979410325860235943212869889180699982022276352803570790507309592797040672567419501980170457749488498717113102204233510168671968152954452110718251363978441268032797486302271355038548916212878489423552001123803309281550956651869459259263573351974292164157870318528292146431228829189347586480060150526258033888427048421990365298936919862101556424987788318163328108844854183758785757182650116897445554557587405870828527649997139475816306854301902687876830026374215481005720450494011465830761026386429001564051964602810581146713673158352922058908900887180533440619355667832642188438595391589214179282296490422065757275374344803542703520399022343367853721374111528775192184697603324191768009021899247715615628070746119109012774649862013903618933615634064913596284423381210038334839296935509843415734066958697775358424924465)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [319628754331143074211932339129870581396902622132879026537893504601725290915074355105558532770937957787423980341884374942274188749985393669,588838196845799222542015346481922289934527635230047734476727414413811878188109264353546604343390663061909998171200190513523941,24665990920427745792970289903944241071243275498,588838196845802529601936989955625540757379877812206308783135656585352389288709933693643879105556372164868282193979319513099531,329669233399483757972621903179025919246,588838196845799222542015346481922294009595387831494239324565414159369018435597782916074488258393232988077199166318010223930639,117296702050541110955075405294264974621119327874331,39516305793589973700825574531646337929682987778231396848771258944585212526506528621979179935852368182469317013141251369651548077534503,39520684120636256276634108023618347773835510118587026168730026521515911231562762465191158624350192295589961929794981971523423296400718,323753448584241579872110662865808673318171291601789060334688089940097913371383356945534537013732326746696160871202740620286063225870593481,6204293317657507113396801587430188411688809953107017870798,4824287387060557722827231034815871877973042749425780205550669989851052561443906428945405157294853179263945177361526722264760954333,4823762508560804470795064920716479414973567110423589999324601032173552370735054542307746648684315665402068307978762121053909134817,2652180038903089790360266055688851036486862543650529552141635009398290119432709431899369985651870374777247937558104599461167834484901572357626,97546877309298701674404950726516043703938845582225979142083374950749361648411763478623802708950104856671402466999686889366589290278262542718730202077905429835263]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 10232293237839380985965460743478942302716288126030355617649701198263753235176419795154896662641335499520998747392301308343793357278457698316298642523558467137269944344779972898853673772332233084349486976584995700755248972164763817547743932826923879366126689012137366711483740959063144033125742121923466022687787129181366625161093379870524602191067669418813499949481080150521091338978765096760466299235894233344274549074702964092970539218114687494670043689316216579368534582806119425001768654454157845105033777127287413523526612520942839036127304335403723783195867230300778116004320873432317240340608674584848574839900072342305998766943377475576978317526950399660255502432859599999980404146370155093662151699574625588538021238160991344764862094661738545762638412318232454800334740699273931631682606230115995573498251544405602573832219413285330146674273694860959985752834454203478416513952920013826210546802799013937823521905130744750010091805154154704665755718510529048403426485395454736685042480471113274297659460720383543691272772313972752442672237903620347219509444187526677694911157742121070383151219534512193248819610783835093205143520041240096442502682821937838701833780594618170521091594183035353558617201874821885658374483522664157465712822164295102318673334770852473853343235015109223353820025000917899007462979968308026274442997700799161062390034325959576502732612565417551310986844083941613568699455661660374214617053522720870197516935883920758927260975417679921373136316571923369436633308448149236769199785511045609476472141742283546070846630610471878472932840736998291212140177832298674332944470627998458084591501877398137482798717480670385676855034765275155423776290393519498419833266688041032140844127861217963286177786510309077581527775441589413735190222277076187975131844195346089770451648445006193428785998402538289780773315420175362656446992047366019809174700563614359933529965746384017846771141106076359758883954438071221807243325614953036402221002419195257474730458520534439859736061258901911380022169812655485476084402934254717259063654812763127694454076648718657190972559259018830524777064811900805651586612481378367069125939112281416198789058232752866095297519246067482693191733145049247281017334267914605130828034315943360549708121831039361134092865067922591581196083766974283818616362246570773873940886815277340382041711757910987697851789025327716928764321452854524226252347922828185771529599165505055078021147432248555473727768051634700036007016334698721831070830473746856085157376443167682754837278758330078199215837755424993413994078956167282097432513232872264219966417911724719796521327543118673200925501396250730991587461308065369051374780517571106540643074803080155488388732761916178234348243232129699995807425885484882760859502685090837334599375493174278646057053737997227472964232940332)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [71879662700903225407960857724844029533023370737622373271968223243886658693499452058274195009919687292386768445489077661329,68478272203774816326929967552271402886094731006793731242697945802892679258160606296606181480920913900281959589581772926611,68942299780248205009993174737770769189973703826247185191744705867241130062033086071674154441038129830554829045766618721940,70285930354271461512782595110873420641835505443610586885143054689616838386761621738368941621348608530054906413519235821205,4823762508560787231064189718379907399143648895652709192135538981001613031946863623658214242129753715352219844176296352884231089845,71879662700903225407960857724844029533023370737622373271968221034175202349403787887667149845868004992763172234499369053961,97837527029368558649967983837280028344755992506384742623110027093183376622836915252528341995011559337093017036876732837076613774008218481063917609504997426442000,4823762508560804470795064920716478747445023820224891834353454101644973919529707409730497870832765211912826328094388801445820477203,212686864563100137416446630164515630872,316485093418338085545147916445166131297017073480347290544128146558002449568759913721748105153373115439637325055897384,587020292931629195391215355912572793658398734963221138102798095884756901514809608747876692200328920871443767109676022970298153,71879662700903225407960857925125415678169877959435695862207768323391014888230344337072368834339028364677010665695592165162,588838196849496768039420998011793828807589895188308393474810670660244633503784317461034399192343056777190159166184258868981547,587020292932860959005028575963936268441802806447339136196517912959195208042206916056431738721984960993476606340364255222673196,4626637436632000305513953748664565101975289403002119499429676911906747881173252089923265149269505576225980246594905128639614005038,316485093711912632821625102439655393603992076495991135882432032136780662440477751415911236003889581915828266658279218,546034822866630625759878830286800365105638432008110525528046404917584391749214009047184103562956809362120693259238737040224056,4823762508560787231064189718379907399143648895652709192133551224130551399050470665577227493131451751071673664874823359752139026249,588841263274920934581161766262597784206273960961427248686635674508522036854301507647473443468934330604805827262041267986608085,4823762508560804469893169482408299299486663238000993167332255194593128118184916480611245449817893240718039679908120244674269130722,39516262470130110224753171830509393899069578097278994461493495540486032918918190235301686818214810068351139116221683801877862508769252,2652199436411544431104601019622093226861036965726295435252870552522084598370108804844913541584763982130847207868203996943671586343318062215167]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1441090877177233736277083393393491540106735242519634355705658980085452508148646461718875574511902572805796050027154263189868935129723009340270410790964243568877060066404697466037509443875824144114279680863814928110976854725216742436781500074846350277219503117395037635587384849632989349985957023298077858484100090549549045746600710298720354810058658545088150545164326357941597175128162843370932754465011140866986772304553020303755276794409943915547726376879375984649793090974176273194199300971255972740958579856310655034658532046582072338336724421220172688118403186918455151908955157614023888618404092533723698183451119759185142862969580522673685675608394545043375990579840178515330623258578604781984918410650139223217623569743428155894561813871547085306688590116518445412638630295473063931003573374279837630808130217556685161303214089564118615830075748969054747247998648769824661916300078983462291668960584788389150612084958979013933731571645323041906109785270642107935333872493860985204973997413341442421813058215741860629743780021374115718837030198934787684882638646838302773833300260145917106544837518337104128114504398299654526147327135939381759395957246717855472986409773835705701018467787043919138188825568203399857486898241834432963336353133513048428018632802288477561536063679179612240183783209479266746506071954487431344029528262406457524958237499188277354791635141618146432172984912690566275551741724935552820824361370341112595573619640370986650796569696898712584358303079071738483895564922232748321235683888480511989612753445575373498495858343506823150975973843888393597236682432004339678323886971532254184974623100205747401132193209445083553923824571756947004772497439163704183629500090565465148738890044916584436517545522524103361577038106493338334379610127095149167200125491936730656591952465896966092717961550575912100975501971739041919544671847887081798946198120841792292202361195645142636209638742464878137968392247770602335013000851740913783216462311932975033983442110078623477776144695000612043830219704691988546048917136484710652608234960668354671870126297539503068233614173733407916360672767629405161452765406560163820407114896816838361360842289560461335854189848305947282855572965654580989023129929852399174629642551497916840020292560899166063103734218084404074457919062350673975155139451953476819571444195492901598353561088530281648444445345788254032737020204127192374991579900662999020017977436707262928743169107175400064022847018478390061690309743564139520368344341069148142869186239416504661632855626180656256447673874363409866383473449223022042863276306818665769010595775470119874804994219484705241341349826108556522845942264647879411822099097348304247113883058385410590063042374805363008759205283423166054956527488877939898921224429292020629141039460522094413334954085076310312073586376739735139295775685865309246694271224714552011969133035047849518028474260078713166366902164)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [38633434255168223333147939018699636697496953144457432072644252870963552169486772295727921241670325830043813654698]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 171 s16 12288 (Replay.Compact.unpack 171 12288 1853998682380140851573771339469195837220308604099147440910135967343147957355473377712302319380023300924232977403396578508630370940526084539405045558393681265656291453357091511904526219294193341161101989252617712270280012645549687083927703048299073292209378678211226734060987679446454129567111120083182221053635814577528122165784765692053426948844381981133250334814818875901542020638375308662381820536302869301359062438296330072825265349260492071986562741877944775900430269215903296314477925197519271503271802654835209921973944469865328319671994847324480247932829774024472221588935407245715941319970277780120503064541452167823261865208215286873474817831862878626694083106395188191408727945706514285870069425013202781025717198342180066147457706411234523361935371240653635529887131795184271401237832501603339276097381683651643440056596723575443125981831718134926215910073457113516935569957538797755270533502736)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 235202681505938093380504814702349500656173123482932513487575700137643991892584 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12458
  rw [show get s17 12458 = 235202681505938093380504814702349500656173123482932513487575700137643991892584 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 235202681505938093380504814702349500656173123482932513487575700137643991892584)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b24 : f 24 = false)
    (b26 : f 26 = true)
    (b28 : f 28 = false)
    (b29 : f 29 = false)
    (b32 : f 32 = true)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b128 : f 128 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 235202681505938093380504814702349500656173123482932513487575700137643991892584 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (235202681505938093380504814702349500656173123482932513487575700137643991892584 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=40 ∨ z.val=45 ∨ z.val=48 ∨ z.val=53 ∨ z.val=56 ∨ z.val=58 ∨ z.val=65 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=257 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b20,b22,b24,b26,b28,b29,b32,b49,b51,b61,b64,b65,b76,b77,b86,b90,b102,b112,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro d mem z inj adj ends l holes seen dbl _s _n orient j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have b15 : plus l z d 15 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b20 : plus l z d 20 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
  have b22 : plus l z d 22 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 21 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 21 0) (portPin (p:=z) (d:=d) (t:=l) hp 21 0 ins (by decide))
  have b24 : plus l z d 24 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j14.mp (eq.mp a))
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
    exact Bool.eq_false_iff.mpr (fun a => j13.mp (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b32 : plus l z d 32 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j12.mpr trivial)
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
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b65 : plus l z d 65 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 0 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 0 1) (portPin (p:=z) (d:=d) (t:=l) hp 0 1 ins (by decide))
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
  have b125 : plus l z d 125 = true := by
    rw [plus,if_pos (by decide)]
    have ins : 60 ∈ d := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl <;> decide
    exact unit27 (f:=total l z d) (x:=slot 60 1) (portPin (p:=z) (d:=d) (t:=l) hp 60 1 ins (by decide))
  have b128 : plus l z d 128 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b20 b22 b24 b26 b28 b29 b32 b49 b51 b61 b64 b65 b76 b77 b86 b90 b102 b112 b113 b125 b128
