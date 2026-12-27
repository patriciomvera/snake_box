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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4211067) (leaf 46734412128261))) (.fork (leaf 4440547) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 4243765) (leaf 138003676356763))) (.fork (.fork (leaf 83022725570691) (leaf 85214231748627)) (.fork (leaf 16084282273381965851) (leaf 56007327))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 4522485) (leaf 57842559)) (.fork (leaf 130303738880045) (leaf 62129454243881)))) (.fork (.fork (leaf 52615184480) (.fork (leaf 131407143526599) (leaf 55597677))) (.fork (.fork (leaf 42548682827) (leaf 130306960629837)) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4210995) (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 16404059292234702979) (leaf 86322065858587)) (.fork (leaf 462973264647) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 54516201) (.fork (leaf 72018749857795) (leaf 95119232770093))) (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 125908377247941) (leaf 65427854876711))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 10 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))) (.fork (.fork (leaf 4538759) (leaf 434381398715)) (.fork (leaf 4292977) (leaf 112706183602189)))) (.fork (.fork (leaf 141303419363561) (.fork (leaf 57236277) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 87421576536091) (leaf 141303956250857)) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661))))) :=
  ⟨⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide)) (by decide +kernel)),⟨(monoC true 25 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 103915996946589) (.fork (leaf 4391265) (leaf 113811198713999))) (.fork (leaf 124806583574659) (.fork (leaf 475457037097) (leaf 96211495673895)))) (.fork (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 43433863667727))) (.fork (.fork (leaf 4407735) (leaf 43219853397)) (.fork (leaf 440421933773) (leaf 4489677))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),⟨(incC true 29 59 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),⟨(monoC true 17 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 38118957065) (leaf 4473219)) (.fork (leaf 34636831121435) (leaf 120409073868827)))) (.fork (.fork (leaf 56728311) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 836910939368709852820780105746) (leaf 53332555800661))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),⟨(incC true 27 55 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 22 8 (by decide)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105066770555) (.fork (leaf 4391291) (leaf 124807926014083))) (.fork (.fork (leaf 85222285795459) (leaf 452503003883)) (.fork (leaf 99516876496949) (leaf 601)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 911196409186092210184163819568) (leaf 4506095))) (.fork (.fork (leaf 4489629) (leaf 467537224469)) (.fork (leaf 67627146567755) (leaf 460020114175))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 54139323))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 140204444672183)) (.fork (leaf 89618989211651) (leaf 96211495673899)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579))) (.fork (.fork (leaf 25840603766799) (leaf 42817151055)) (.fork (leaf 88520954880137) (leaf 53598585))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 470893077275) (leaf 67626072629275))) (.fork (leaf 4424193) (.fork (leaf 136903762026649) (leaf 107213323526147)))) (.fork (.fork (leaf 69826438094895) (.fork (leaf 28039358603267) (leaf 4227393))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 4260137) (leaf 132505178579145))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384681) (.fork (leaf 4374829) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 51809779796) (leaf 55450203)) (.fork (leaf 42145980485) (leaf 767577832769376733023948816406)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 435992208065) (leaf 57285435))) (.fork (.fork (leaf 4407727) (leaf 4456857)) (.fork (leaf 56367819) (leaf 124801751244899))))) :=
  ⟨⟨⟨(endC h 19 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩,⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),⟨(incC true 3 7 3 (by decide +kernel)),(monoC true 25 9 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54352341) (.fork (leaf 4587983) (leaf 1242968575382764907675556429942))) (.fork (.fork (leaf 476933612333) (leaf 15976165094388424707)) (.fork (leaf 43756789853) (leaf 4407775)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 53926305) (leaf 139104664330421))) (.fork (.fork (leaf 861672762837928402911926779932) (leaf 52228882915343)) (.fork (leaf 4440523) (leaf 48453926946))))) :=
  ⟨⟨⟨(monoC true 9 6 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 11 (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),⟨(monoC true 7 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535))) (.fork (.fork (leaf 4374827) (leaf 4342099)) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 49796268086) (leaf 55531042021381))) (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 134702591025205) (leaf 40132468775))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 11 [15, 27, 43] (by decide)) (by decide +kernel)),⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138003407790235) (.fork (leaf 109411004637315) (leaf 112706183635021))) (.fork (leaf 4407791) (.fork (leaf 1020129090227928585098253926428) (leaf 57056031)))) (.fork (.fork (leaf 44964896879) (.fork (leaf 35738356211743) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 96210421899303) (leaf 4440533)) (.fork (leaf 66527500754985) (leaf 55614063))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 24 6 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42682916941) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860))) (.fork (.fork (leaf 88521357598865) (leaf 57465681)) (.fork (leaf 132503030849709) (leaf 67626206978075)))) (.fork (.fork (leaf 1267728283084220674326203465856) (.fork (leaf 107211712913411) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 16480603444543774819) (leaf 817101480593356629586108497930)) (.fork (leaf 130307497500845) (leaf 120407060602907))))) :=
  ⟨⟨⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 1104319288916514748262704726078) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 54663675) (leaf 732911281978543932467369525284)) (.fork (leaf 4276601) (leaf 72022507954179)))) (.fork (.fork (leaf 130303739125805) (.fork (leaf 1252872095844639916863203786938) (leaf 4292909))) (.fork (.fork (leaf 4243837) (leaf 51407077454)) (.fork (leaf 4473317) (leaf 42334217707533))))) :=
  ⟨⟨⟨(monoC true 21 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 623) (.fork (leaf 53205321) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4473321) (leaf 1010214688548219814063071363096)) (.fork (leaf 461496689413) (leaf 42686259806)))) (.fork (.fork (leaf 58203051) (.fork (leaf 4391295) (leaf 457201197817))) (.fork (.fork (leaf 4522423) (leaf 647)) (.fork (leaf 55528894341157) (leaf 4587981))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 3 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 30 10 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 4473267))) (.fork (leaf 575) (.fork (leaf 4530727) (leaf 34636696870935)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 464852542219) (leaf 48051224604))) (.fork (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392)) (.fork (leaf 4292907) (leaf 137997233119323))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),⟨(monoC true 27 10 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel)),⟨(incC true 22 44 9 (by decide +kernel)),(carry (missingC h 13 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384725) (.fork (leaf 140204578660475) (leaf 4522451))) (.fork (.fork (leaf 117111747322053) (leaf 50601672770)) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 4972718) (leaf 65424633258023))) (.fork (.fork (leaf 53008689) (leaf 53330676293663)) (.fork (leaf 4571549) (leaf 57105189))))) :=
  ⟨⟨⟨(endC h 41 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 131403384741935) (.fork (leaf 68727060930605) (leaf 15940171481205268579))) (.fork (.fork (leaf 56187573) (leaf 138001260109979)) (.fork (leaf 4325729) (leaf 45636067449)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 443643552467) (leaf 124805644050563))) (.fork (.fork (leaf 58022805) (leaf 4235779)) (.fork (leaf 4211071) (leaf 127007083520135))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),⟨(incC true 8 16 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 69827109511271))) (.fork (.fork (leaf 4588017) (leaf 88521223381137)) (.fork (leaf 57613155) (leaf 22541129293829)))) (.fork (.fork (leaf 132503030833297) (.fork (leaf 4432411) (leaf 4456905))) (.fork (.fork (leaf 120406926319643) (leaf 464449839883)) (.fork (leaf 4325697) (leaf 129207986053219))))) :=
  ⟨⟨⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 448207512287) (.fork (leaf 137997098901619) (leaf 4309329))) (.fork (leaf 130303739076653) (.fork (leaf 52212482138) (leaf 631)))) (.fork (.fork (leaf 4276535) (.fork (leaf 110511187435657) (leaf 437334549187))) (.fork (.fork (leaf 121509793800269) (leaf 68727597867061)) (.fork (leaf 4506031) (leaf 141303956250817))))) :=
  ⟨⟨⟨(incC true 11 22 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 76425118900227) (.fork (leaf 69826572574823) (leaf 16516663028424859803))) (.fork (.fork (leaf 138004481728715) (leaf 4538777)) (.fork (leaf 124801482776611) (leaf 100617059360903)))) (.fork (.fork (leaf 58399683) (.fork (leaf 11545476112387) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 119307280507029) (leaf 655)) (.fork (leaf 112711552868493) (leaf 53959077))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 31 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(monoC true 7 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4211023) (.fork (leaf 473577759523) (leaf 583))) (.fork (.fork (leaf 4210975) (leaf 56908557)) (.fork (leaf 133605897822307) (leaf 55073325)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 140204713140347))) (.fork (.fork (leaf 4243835) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),⟨(incC true 28 56 8 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4276533) (.fork (leaf 138003407855771) (leaf 91818818592899))) (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 121506572230797)) (.fork (leaf 4432411) (leaf 85214231748619)))) (.fork (.fork (leaf 16079778123998781467) (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 665) (leaf 35738356211759)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424149) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (leaf 635) (.fork (leaf 437603017411) (leaf 68727329169461)))) (.fork (.fork (leaf 57449295) (.fork (leaf 80823433846787) (leaf 69826572574767))) (.fork (.fork (leaf 132507057627309) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 4309265))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩,⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 26 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 54532587) (leaf 114912858284177))) (.fork (.fork (leaf 72019286728707) (leaf 138004481663099)) (.fork (leaf 940910596906454227163330347068) (leaf 56631493189671)))) (.fork (.fork (leaf 55401045) (.fork (leaf 24740152582149) (leaf 4522421))) (.fork (.fork (leaf 615) (leaf 139103053652125)) (.fork (leaf 4309361) (leaf 1064700371365736244199323451438))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)) (by decide +kernel)),⟨(monoC true 10 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 4 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 54303183)) (.fork (leaf 4407759) (leaf 53331750395977)))) (.fork (.fork (leaf 58186665) (.fork (leaf 54494462076) (leaf 4407703))) (.fork (.fork (leaf 457066963705) (leaf 645)) (.fork (leaf 53778831) (leaf 29140078370853))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 30 9 (by decide)),⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506061) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (.fork (leaf 40134925950981) (leaf 68725718556749)) (.fork (leaf 569) (leaf 52229017165851)))) (.fork (.fork (leaf 4587977) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 46732801122309)) (.fork (leaf 129208120270947) (leaf 54876693))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4210987) (.fork (leaf 132505178546321) (leaf 137997233119347))) (.fork (leaf 48934106603603) (.fork (leaf 140204578857083) (leaf 124808194449539)))) (.fork (.fork (leaf 55253571) (.fork (leaf 40669405231) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 52822711) (leaf 121509793849421)) (.fork (leaf 4522397) (leaf 57088803))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 14 6 (by decide)),⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 1 2 1 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 16408510665058967587) (leaf 56171187))) (.fork (.fork (leaf 138001394393243) (leaf 45501833335)) (.fork (leaf 69823350956063) (leaf 443509318355)))) (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 53331750412361) (leaf 58006419))) (.fork (.fork (leaf 107211175518211) (leaf 4555181)) (.fork (leaf 4587989) (leaf 62129454227497))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),(monoC true 29 9 (by decide))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 639) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4530727) (leaf 106114751766673)) (.fork (leaf 53332555767885) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 136904835801289) (.fork (leaf 16480616639220310139) (leaf 120407194820635))) (.fork (.fork (leaf 45631544647683) (leaf 4407743)) (.fork (leaf 46843117578) (leaf 4260161))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 448073278175) (.fork (leaf 4276521) (leaf 114912724066449))) (.fork (.fork (leaf 58384685) (leaf 4522491)) (.fork (leaf 1158785629363639204299945443412) (leaf 121510330736837)))) (.fork (.fork (leaf 51944013910) (.fork (leaf 131407277777123) (leaf 629))) (.fork (.fork (leaf 4210999) (leaf 130306960629957)) (.fork (leaf 67627683438675) (leaf 138004616012003))))) :=
  ⟨⟨⟨(incC true 11 22 5 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 21 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473241) (.fork (leaf 124802288115811) (leaf 114912858317001))) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 62128917192777) (leaf 4407799)))) (.fork (.fork (leaf 58383297) (.fork (leaf 85214231765019) (leaf 15971660945005240323))) (.fork (.fork (leaf 136905372803301) (leaf 55958169)) (.fork (leaf 653) (leaf 111610833232003))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 31 10 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩,⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 134705544077493))) (.fork (.fork (leaf 4596271) (leaf 52231030431771)) (.fork (leaf 131407143362735) (leaf 56892171)))) (.fork (.fork (leaf 129207851311203) (.fork (leaf 990414901474535384244131266576) (leaf 55056939))) (.fork (.fork (leaf 137996964552795) (leaf 1054795642494563965795006758954)) (.fork (leaf 139105067163771) (leaf 4596271))))) :=
  ⟨⟨⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 61029942616163) (.fork (leaf 4571537) (leaf 452368769771))) (.fork (.fork (leaf 103915996749877) (leaf 599)) (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 112707257376845) (.fork (leaf 4424093) (leaf 53332287332425))) (.fork (.fork (leaf 4210991) (leaf 85218258313243)) (.fork (leaf 67627280851043) (leaf 119309428007063))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 671) (leaf 54122937)) (.fork (leaf 53331750412365) (leaf 473980461859)))) (.fork (.fork (leaf 4440493) (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 1138976170883411369896696709196) (leaf 4456945))))) :=
  ⟨⟨⟨(monoC true 19 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),⟨(incC true 16 32 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 470758843163) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040))) (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 125909315919971)))) (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 54680061) (leaf 4301323))) (.fork (.fork (leaf 97318390243373) (leaf 4407803)) (.fork (leaf 4309293) (leaf 4268551))))) :=
  ⟨⟨⟨(incC true 26 52 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)) (by decide +kernel)),⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55433817) (.fork (leaf 41877512257) (leaf 1178595087991454503742496538716))) (.fork (.fork (leaf 435857973953) (leaf 121510062301261)) (.fork (leaf 4391281) (leaf 57269049)))) (.fork (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 851768033450220264447797690392) (leaf 119311441764553))) (.fork (.fork (leaf 56351433) (leaf 124801348558915)) (.fork (leaf 5218911) (leaf 54335955))))) :=
  ⟨⟨⟨(monoC true 15 6 (by decide)),⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),(monoC true 25 8 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62128917192781) (.fork (leaf 476799378221) (leaf 136904835915977))) (.fork (.fork (leaf 55827081) (leaf 4555191)) (.fork (leaf 43488321625) (leaf 440690401997)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 38655893521) (leaf 114912858317003))) (.fork (.fork (leaf 132507191861423) (leaf 54431396159491)) (.fork (leaf 127008828055651) (leaf 55024167))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 117110136316053) (leaf 452771472107)) (.fork (leaf 69825498701855) (leaf 65424633258007)))) (.fork (.fork (leaf 4473223) (.fork (leaf 53002939) (leaf 4227441))) (.fork (.fork (leaf 467805692693) (leaf 66526963769417)) (.fork (leaf 62129722466349) (leaf 15935667331822084195))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel)),⟨(incC true 2 4 1 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 24 49 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1208304440598833875863278518376) (.fork (leaf 1010224360840251973481186525208) (leaf 138001260044443))) (.fork (leaf 4342113) (.fork (leaf 681) (leaf 66528440295513)))) (.fork (.fork (leaf 62128917192783) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (.fork (leaf 4235779) (leaf 55777923)) (.fork (leaf 43085619283) (leaf 53746059))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩,⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54428711542787) (.fork (leaf 4424141) (leaf 138005152948451))) (.fork (.fork (leaf 40133315338245) (leaf 68725987057741)) (.fork (leaf 4555265) (leaf 99513654485043)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 18144022454295) (leaf 4473289))) (.fork (.fork (leaf 102814740209691) (leaf 56711925)) (.fork (leaf 4555199) (leaf 47245819920))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 7 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)) (by decide +kernel)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4358465) (.fork (leaf 133606032564323) (leaf 132505178579089))) (.fork (.fork (leaf 137997098901611) (leaf 1158778375661147563935220793428)) (.fork (leaf 66528037642343) (leaf 100615582834823)))) (.fork (.fork (leaf 42414448713) (.fork (leaf 53401953) (leaf 66528306044981))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 80823165411331)) (.fork (leaf 16512158879041675419) (leaf 138004481728683))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56498907) (.fork (leaf 140200551833775) (leaf 124802288148579))) (.fork (.fork (leaf 133) (leaf 54483429)) (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 478410187567) (leaf 37933755179011))) (.fork (.fork (leaf 131403384971311) (leaf 140204578693311)) (.fork (leaf 4407751) (leaf 136904835899593))))) :=
  ⟨⟨⟨(monoC true 21 5 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55990941) (.fork (leaf 871577492225609515379708264480) (leaf 35738221977645))) (.fork (leaf 112711552966797) (.fork (leaf 4440565) (leaf 57826173)))) (.fork (.fork (leaf 134702322065461) (.fork (leaf 121506840682651) (leaf 466194883345))) (.fork (.fork (leaf 4243813) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 139105066262651))))) :=
  ⟨⟨⟨(monoC true 18 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384765) (.fork (leaf 1138976170883411369896294056012) (leaf 64328208916533))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 1267728283084220669928156954752) (leaf 4276531)))) (.fork (.fork (leaf 89619526868995) (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463))) (.fork (.fork (leaf 102814874558491) (leaf 4342033)) (.fork (leaf 1104319288916514748262167855166) (leaf 831958574674831012416107118608))))) :=
  ⟨⟨⟨(endC h 61 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384657) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 4243757) (leaf 4440549)) (.fork (leaf 55417431) (leaf 41743278143)))) (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 84122371432583) (leaf 53188935))) (.fork (.fork (leaf 4334095) (leaf 57252663)) (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857))))) :=
  ⟨⟨⟨(endC h 7 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 5 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 124801751228515) (leaf 5014111)) (.fork (leaf 54319569) (leaf 1242968575345848894931856703606)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 54628696190) (leaf 132506789404873)) (.fork (leaf 55810695) (leaf 43354087511))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel)),⟨(incC true 30 61 9 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 7 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1183547452611514839356069363806) (.fork (leaf 440556167885) (leaf 29140078338053))) (.fork (leaf 4538829) (.fork (leaf 827006209981051255601953849358) (leaf 472235418401)))) (.fork (.fork (leaf 4440499) (.fork (leaf 38521659407) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 4407707) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 137997233119339))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel)),⟨(incC true 6 13 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4211027) (.fork (leaf 1247918824308831417896466317432) (leaf 4243797))) (.fork (.fork (leaf 140204578791547) (leaf 124808731320451)) (.fork (leaf 116008879808643) (leaf 452637237995)))) (.fork (.fork (leaf 134702322327605) (.fork (leaf 69825498701903) (leaf 4972590))) (.fork (.fork (leaf 4407687) (leaf 53328528793617)) (.fork (leaf 911196409186092210184164016176) (leaf 4538781))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 467671458581) (.fork (leaf 141304358969585) (leaf 16404006515675783203))) (.fork (.fork (leaf 460154348287) (leaf 138001528610971)) (.fork (leaf 679) (leaf 96216999387271)))) (.fork (.fork (leaf 54155709) (.fork (leaf 1143923699357457876775989264462) (leaf 4465183))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927)) (.fork (leaf 53689057392) (leaf 455858856691))))) :=
  ⟨⟨⟨(incC true 24 49 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 8 5 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),(incC true 16 32 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 119310501748873))) (.fork (.fork (leaf 1138976170883411369896697168012) (leaf 4555249)) (.fork (leaf 68725987057749) (leaf 4424137)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (.fork (leaf 4292929) (leaf 54712833)) (.fork (leaf 4309289) (leaf 137997233135739))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 4391293) (leaf 135805324288227))) (.fork (leaf 42280214599) (.fork (leaf 4440541) (leaf 53385567)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 53332555735117) (leaf 138004750229731))) (.fork (.fork (leaf 4522393) (leaf 124801482776643)) (.fork (leaf 931005867666333557035696324664) (leaf 478275953455))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(monoC true 4 2 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 7147429601283) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852)))) (.fork (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4506059)) (.fork (leaf 140203773255855) (leaf 466060649233))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 28 8 (by decide)),⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 4473337)) (.fork (leaf 4407723) (leaf 139105067032699)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 4588003) (leaf 55237185)) (.fork (leaf 53332690001999) (leaf 40266702889))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 13 26 5 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 130306960629963) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 4440477) (leaf 57072417)) (.fork (leaf 66526963769429) (leaf 56154801)))) (.fork (.fork (leaf 45099130993) (.fork (leaf 35738356146207) (leaf 443375084243))) (.fork (.fork (leaf 57990033) (leaf 4489645)) (.fork (leaf 4522453) (leaf 53286355050))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩⟩⟩,⟨⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55630449) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713))) (.fork (leaf 67626072694811) (.fork (leaf 1267728283084220674327277469824) (leaf 119311307448473)))) (.fork (.fork (leaf 107212249784323) (.fork (leaf 61029808201775) (leaf 4211019))) (.fork (.fork (leaf 127008827564131) (leaf 46574649350)) (.fork (leaf 447939044063) (leaf 4227369))))) :=
  ⟨⟨⟨(monoC true 16 7 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 11 22 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4555237) (leaf 42334217674757))) (.fork (.fork (leaf 625) (leaf 67627817787491)) (.fork (leaf 53332287299657) (leaf 461630923525)))) (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 53331750395921) (leaf 58219437))) (.fork (.fork (leaf 649) (leaf 30239724216359)) (.fork (leaf 139104664461493) (leaf 577))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 34636696870927) (leaf 4407755))) (.fork (.fork (leaf 112706183602251) (leaf 4522395)) (.fork (leaf 56875785) (leaf 133606435217507)))) (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 4358443))) (.fork (.fork (leaf 137996964618331) (leaf 58384737)) (.fork (leaf 138005018534011) (leaf 68727732084829))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),⟨(monoC true 13 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 4440501) (leaf 121510330736797))) (.fork (.fork (leaf 112707257475149) (leaf 86322064891931)) (.fork (leaf 1010224360840251973481320742936) (leaf 4366867)))) (.fork (.fork (leaf 69823216607263) (.fork (leaf 443777786579) (leaf 124806046703747))) (.fork (.fork (leaf 58039191) (leaf 4268551)) (.fork (leaf 4211031) (leaf 119311441272983))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 54, 102] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel)),⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 11 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 643) (.fork (leaf 53762445) (leaf 54429248413699))) (.fork (leaf 4440525) (.fork (leaf 69827109511223) (leaf 138005287166179)))) (.fork (.fork (leaf 57629541) (.fork (leaf 4506057) (leaf 120406926254107))) (.fork (.fork (leaf 464584073995) (leaf 47380054034)) (.fork (leaf 4374849) (leaf 125909316690019))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)) (by decide +kernel))⟩⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54843921) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 58384705)) (.fork (leaf 130304812884013) (leaf 34637770743847)))) (.fork (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 62129454243913) (leaf 118207768879239))) (.fork (.fork (leaf 633) (leaf 437468783299)) (.fork (leaf 66528305913909) (leaf 57432909))))) :=
  ⟨⟨⟨(monoC true 12 3 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(endC h 31 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4276569) (.fork (leaf 99517815234611) (leaf 119311441666201))) (.fork (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792)) (.fork (leaf 62129856897071) (leaf 16408563441617887363)))) (.fork (.fork (leaf 87421711769627) (.fork (leaf 56515293) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 4555255)) (.fork (leaf 127005338427527) (leaf 7129))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel)),⟨(monoC true 21 6 (by decide)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel)),(limitC h true)⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 871577492225609516479219892256) (leaf 53975463))) (.fork (.fork (leaf 4473333) (leaf 473711993635)) (.fork (leaf 103916265447477) (leaf 4243805)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 56924943) (leaf 49259331630))) (.fork (.fork (leaf 4407779) (leaf 4456849)) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),⟨(monoC true 23 9 (by decide)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 841863304062557165278745624596) (.fork (leaf 4211067) (leaf 46734412128261))) (.fork (leaf 4440547) (.fork (leaf 4489617) (leaf 101716973625397)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 4243765) (leaf 138003676356763))) (.fork (.fork (leaf 83022725570691) (leaf 85214231748627)) (.fork (leaf 16084282273381965851) (leaf 56007327))))) (.fork (.fork (.fork (leaf 871577492225609516479488327712) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 4522485) (leaf 57842559)) (.fork (leaf 130303738880045) (leaf 62129454243881)))) (.fork (.fork (leaf 52615184480) (.fork (leaf 131407143526599) (leaf 55597677))) (.fork (.fork (leaf 42548682827) (leaf 130306960629837)) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (.fork (leaf 107211444477955) (leaf 1129071441495734758279360872520))) (.fork (.fork (leaf 16404059292234702979) (leaf 86322065858587)) (.fork (leaf 462973264647) (leaf 792339658304644127970357018656)))) (.fork (.fork (leaf 54516201) (.fork (leaf 72018749857795) (leaf 95119232770093))) (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 125908377247941) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 51004375112) (.fork (leaf 1198399711211152762293703704676) (leaf 41206341687))) (.fork (.fork (leaf 4538759) (leaf 434381398715)) (.fork (leaf 4292977) (leaf 112706183602189)))) (.fork (.fork (leaf 141303419363561) (.fork (leaf 57236277) (leaf 1064700371882249584611865772078))) (.fork (.fork (leaf 87421576536091) (leaf 141303956250857)) (.fork (leaf 1010224360840220446634527490072) (leaf 56318661))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915996946589) (.fork (leaf 4391265) (leaf 113811198713999))) (.fork (leaf 124806583574659) (.fork (leaf 475457037097) (leaf 96211495673895)))) (.fork (.fork (leaf 54225993848) (.fork (leaf 55794309) (leaf 43433863667727))) (.fork (.fork (leaf 4407735) (leaf 43219853397)) (.fork (leaf 440421933773) (leaf 4489677))))) (.fork (.fork (.fork (leaf 138005018599635) (.fork (leaf 472101184289) (leaf 1074605100974805312646807699506))) (.fork (.fork (leaf 38118957065) (leaf 4473219)) (.fork (leaf 34636831121435) (leaf 120409073868827)))) (.fork (.fork (leaf 56728311) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 836910939368709852820780105746) (leaf 53332555800661)))))) (.fork (.fork (.fork (.fork (leaf 139105066770555) (.fork (leaf 4391291) (leaf 124807926014083))) (.fork (.fork (leaf 85222285795459) (leaf 452503003883)) (.fork (leaf 99516876496949) (leaf 601)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 911196409186092210184163819568) (leaf 4506095))) (.fork (.fork (leaf 4489629) (leaf 467537224469)) (.fork (leaf 67627146567755) (leaf 460020114175))))) (.fork (.fork (.fork (leaf 673) (.fork (leaf 69823350956079) (leaf 54139323))) (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 140204444672183)) (.fork (leaf 89618989211651) (leaf 96211495673899)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579))) (.fork (.fork (leaf 25840603766799) (leaf 42817151055)) (.fork (leaf 88520954880137) (leaf 53598585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 470893077275) (leaf 67626072629275))) (.fork (leaf 4424193) (.fork (leaf 136903762026649) (leaf 107213323526147)))) (.fork (.fork (leaf 69826438094895) (.fork (leaf 28039358603267) (leaf 4227393))) (.fork (.fork (leaf 4563499) (leaf 54696447)) (.fork (leaf 4260137) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 58384681) (.fork (leaf 4374829) (leaf 1158785629363652716748094996564))) (.fork (.fork (leaf 51809779796) (leaf 55450203)) (.fork (leaf 42145980485) (leaf 767577832769376733023948816406)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 435992208065) (leaf 57285435))) (.fork (.fork (leaf 4407727) (leaf 4456857)) (.fork (leaf 56367819) (leaf 124801751244899)))))) (.fork (.fork (.fork (.fork (leaf 54352341) (.fork (leaf 4587983) (leaf 1242968575382764907675556429942))) (.fork (.fork (leaf 476933612333) (leaf 15976165094388424707)) (.fork (leaf 43756789853) (leaf 4407775)))) (.fork (.fork (leaf 94018647187587) (.fork (leaf 53926305) (leaf 139104664330421))) (.fork (.fork (leaf 861672762837928402911926779932) (leaf 52228882915343)) (.fork (leaf 4440523) (leaf 48453926946))))) (.fork (.fork (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535))) (.fork (.fork (leaf 4374827) (leaf 4342099)) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 49796268086) (leaf 55531042021381))) (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 134702591025205) (leaf 40132468775))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (.fork (leaf 109411004637315) (leaf 112706183635021))) (.fork (leaf 4407791) (.fork (leaf 1020129090227928585098253926428) (leaf 57056031)))) (.fork (.fork (leaf 44964896879) (.fork (leaf 35738356211743) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 96210421899303) (leaf 4440533)) (.fork (leaf 66527500754985) (leaf 55614063))))) (.fork (.fork (.fork (leaf 42682916941) (.fork (leaf 53565813) (leaf 1138976170883397857448144502860))) (.fork (.fork (leaf 88521357598865) (leaf 57465681)) (.fork (leaf 132503030849709) (leaf 67626206978075)))) (.fork (.fork (leaf 1267728283084220674326203465856) (.fork (leaf 107211712913411) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 16480603444543774819) (leaf 817101480593356629586108497930)) (.fork (leaf 130307497500845) (leaf 120407060602907)))))) (.fork (.fork (.fork (.fork (leaf 56548065) (.fork (leaf 1104319288916514748262704726078) (leaf 792339658304644129070137147440))) (.fork (.fork (leaf 54663675) (leaf 732911281978543932467369525284)) (.fork (leaf 4276601) (leaf 72022507954179)))) (.fork (.fork (leaf 130303739125805) (.fork (leaf 1252872095844639916863203786938) (leaf 4292909))) (.fork (.fork (leaf 4243837) (leaf 51407077454)) (.fork (leaf 4473317) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 623) (.fork (leaf 53205321) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4473321) (leaf 1010214688548219814063071363096)) (.fork (leaf 461496689413) (leaf 42686259806)))) (.fork (.fork (leaf 58203051) (.fork (leaf 4391295) (leaf 457201197817))) (.fork (.fork (leaf 4522423) (leaf 647)) (.fork (leaf 55528894341157) (leaf 4587981))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 57662313) (leaf 4473267))) (.fork (leaf 575) (.fork (leaf 4530727) (leaf 34636696870935)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 464852542219) (leaf 48051224604))) (.fork (.fork (leaf 54430859288579) (leaf 990414902064898750246514917392)) (.fork (leaf 4292907) (leaf 137997233119323))))) (.fork (.fork (.fork (leaf 58384725) (.fork (leaf 140204578660475) (leaf 4522451))) (.fork (.fork (leaf 117111747322053) (leaf 50601672770)) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 4972718) (leaf 65424633258023))) (.fork (.fork (leaf 53008689) (leaf 53330676293663)) (.fork (leaf 4571549) (leaf 57105189)))))) (.fork (.fork (.fork (.fork (leaf 131403384741935) (.fork (leaf 68727060930605) (leaf 15940171481205268579))) (.fork (.fork (leaf 56187573) (leaf 138001260109979)) (.fork (leaf 4325729) (leaf 45636067449)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 443643552467) (leaf 124805644050563))) (.fork (.fork (leaf 58022805) (leaf 4235779)) (.fork (leaf 4211071) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 53823291506) (.fork (leaf 641) (leaf 69827109511271))) (.fork (.fork (leaf 4588017) (leaf 88521223381137)) (.fork (leaf 57613155) (leaf 22541129293829)))) (.fork (.fork (leaf 132503030833297) (.fork (leaf 4432411) (leaf 4456905))) (.fork (.fork (leaf 120406926319643) (leaf 464449839883)) (.fork (leaf 4325697) (leaf 129207986053219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 448207512287) (.fork (leaf 137997098901619) (leaf 4309329))) (.fork (leaf 130303739076653) (.fork (leaf 52212482138) (leaf 631)))) (.fork (.fork (leaf 4276535) (.fork (leaf 110511187435657) (leaf 437334549187))) (.fork (.fork (leaf 121509793800269) (leaf 68727597867061)) (.fork (leaf 4506031) (leaf 141303956250817))))) (.fork (.fork (.fork (leaf 76425118900227) (.fork (leaf 69826572574823) (leaf 16516663028424859803))) (.fork (.fork (leaf 138004481728715) (leaf 4538777)) (.fork (leaf 124801482776611) (leaf 100617059360903)))) (.fork (.fork (leaf 58399683) (.fork (leaf 11545476112387) (leaf 747768376060085868192602570766))) (.fork (.fork (leaf 119307280507029) (leaf 655)) (.fork (leaf 112711552868493) (leaf 53959077)))))) (.fork (.fork (.fork (.fork (leaf 4211023) (.fork (leaf 473577759523) (leaf 583))) (.fork (.fork (leaf 4210975) (leaf 56908557)) (.fork (leaf 133605897822307) (leaf 55073325)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 4497955) (leaf 140204713140347))) (.fork (.fork (leaf 4243835) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593))))) (.fork (.fork (.fork (leaf 4276533) (.fork (leaf 138003407855771) (leaf 91818818592899))) (.fork (.fork (leaf 1223161534459014884902752075886) (leaf 121506572230797)) (.fork (leaf 4432411) (leaf 85214231748619)))) (.fork (.fork (leaf 16079778123998781467) (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248))) (.fork (.fork (leaf 665) (leaf 35738356211759)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424149) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (leaf 635) (.fork (leaf 437603017411) (leaf 68727329169461)))) (.fork (.fork (leaf 57449295) (.fork (leaf 80823433846787) (leaf 69826572574767))) (.fork (.fork (leaf 132507057627309) (leaf 86322065793051)) (.fork (leaf 56531679) (leaf 4309265))))) (.fork (.fork (.fork (leaf 792339658304644129070137081888) (.fork (leaf 54532587) (leaf 114912858284177))) (.fork (.fork (leaf 72019286728707) (leaf 138004481663099)) (.fork (leaf 940910596906454227163330347068) (leaf 56631493189671)))) (.fork (.fork (leaf 55401045) (.fork (leaf 24740152582149) (leaf 4522421))) (.fork (.fork (leaf 615) (leaf 139103053652125)) (.fork (leaf 4309361) (leaf 1064700371365736244199323451438)))))) (.fork (.fork (.fork (.fork (leaf 68726792233005) (.fork (leaf 16516627844052246619) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 54303183)) (.fork (leaf 4407759) (leaf 53331750395977)))) (.fork (.fork (leaf 58186665) (.fork (leaf 54494462076) (leaf 4407703))) (.fork (.fork (leaf 457066963705) (leaf 645)) (.fork (leaf 53778831) (leaf 29140078370853))))) (.fork (.fork (.fork (leaf 4506061) (.fork (leaf 138005018599603) (leaf 57645927))) (.fork (.fork (leaf 40134925950981) (leaf 68725718556749)) (.fork (leaf 569) (leaf 52229017165851)))) (.fork (.fork (leaf 4587977) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 46732801122309)) (.fork (leaf 129208120270947) (leaf 54876693))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (.fork (leaf 132505178546321) (leaf 137997233119347))) (.fork (leaf 48934106603603) (.fork (leaf 140204578857083) (leaf 124808194449539)))) (.fork (.fork (leaf 55253571) (.fork (leaf 40669405231) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 52822711) (leaf 121509793849421)) (.fork (leaf 4522397) (leaf 57088803))))) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 16408510665058967587) (leaf 56171187))) (.fork (.fork (leaf 138001394393243) (leaf 45501833335)) (.fork (leaf 69823350956063) (leaf 443509318355)))) (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 53331750412361) (leaf 58006419))) (.fork (.fork (leaf 107211175518211) (leaf 4555181)) (.fork (leaf 4587989) (leaf 62129454227497)))))) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 639) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4530727) (leaf 106114751766673)) (.fork (leaf 53332555767885) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 136904835801289) (.fork (leaf 16480616639220310139) (leaf 120407194820635))) (.fork (.fork (leaf 45631544647683) (leaf 4407743)) (.fork (leaf 46843117578) (leaf 4260161))))) (.fork (.fork (.fork (leaf 448073278175) (.fork (leaf 4276521) (leaf 114912724066449))) (.fork (.fork (leaf 58384685) (leaf 4522491)) (.fork (leaf 1158785629363639204299945443412) (leaf 121510330736837)))) (.fork (.fork (leaf 51944013910) (.fork (leaf 131407277777123) (leaf 629))) (.fork (.fork (leaf 4210999) (leaf 130306960629957)) (.fork (leaf 67627683438675) (leaf 138004616012003)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (.fork (leaf 124802288115811) (leaf 114912858317001))) (.fork (leaf 931005867666333555936184696888) (.fork (leaf 62128917192777) (leaf 4407799)))) (.fork (.fork (leaf 58383297) (.fork (leaf 85214231765019) (leaf 15971660945005240323))) (.fork (.fork (leaf 136905372803301) (leaf 55958169)) (.fork (leaf 653) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 53942691) (.fork (leaf 56628003282983) (leaf 134705544077493))) (.fork (.fork (leaf 4596271) (leaf 52231030431771)) (.fork (leaf 131407143362735) (leaf 56892171)))) (.fork (.fork (leaf 129207851311203) (.fork (leaf 990414901474535384244131266576) (leaf 55056939))) (.fork (.fork (leaf 137996964552795) (leaf 1054795642494563965795006758954)) (.fork (leaf 139105067163771) (leaf 4596271)))))) (.fork (.fork (.fork (.fork (leaf 61029942616163) (.fork (leaf 4571537) (leaf 452368769771))) (.fork (.fork (leaf 103915996749877) (leaf 599)) (.fork (leaf 91819355463811) (leaf 911196409186092209084383756336)))) (.fork (.fork (leaf 112707257376845) (.fork (leaf 4424093) (leaf 53332287332425))) (.fork (.fork (leaf 4210991) (leaf 85218258313243)) (.fork (leaf 67627280851043) (leaf 119309428007063))))) (.fork (.fork (.fork (leaf 56138415) (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296))) (.fork (.fork (leaf 671) (leaf 54122937)) (.fork (leaf 53331750412365) (leaf 473980461859)))) (.fork (.fork (leaf 4440493) (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 1138976170883411369896696709196) (leaf 4456945))))))) (.fork (.fork (.fork (.fork (.fork (leaf 470758843163) (.fork (leaf 89620063739907) (leaf 1129071441495734758279361364040))) (.fork (leaf 16476099295160590435) (.fork (leaf 139104127393965) (leaf 125909315919971)))) (.fork (.fork (leaf 792339655980340863884071403552) (.fork (leaf 54680061) (leaf 4301323))) (.fork (.fork (leaf 97318390243373) (leaf 4407803)) (.fork (leaf 4309293) (leaf 4268551))))) (.fork (.fork (.fork (leaf 55433817) (.fork (leaf 41877512257) (leaf 1178595087991454503742496538716))) (.fork (.fork (leaf 435857973953) (leaf 121510062301261)) (.fork (leaf 4391281) (leaf 57269049)))) (.fork (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 851768033450220264447797690392) (leaf 119311441764553))) (.fork (.fork (leaf 56351433) (leaf 124801348558915)) (.fork (leaf 5218911) (leaf 54335955)))))) (.fork (.fork (.fork (.fork (leaf 62128917192781) (.fork (leaf 476799378221) (leaf 136904835915977))) (.fork (.fork (leaf 55827081) (leaf 4555191)) (.fork (leaf 43488321625) (leaf 440690401997)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 38655893521) (leaf 114912858317003))) (.fork (.fork (leaf 132507191861423) (leaf 54431396159491)) (.fork (leaf 127008828055651) (leaf 55024167))))) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 117110136316053) (leaf 452771472107)) (.fork (leaf 69825498701855) (leaf 65424633258007)))) (.fork (.fork (leaf 4473223) (.fork (leaf 53002939) (leaf 4227441))) (.fork (.fork (leaf 467805692693) (leaf 66526963769417)) (.fork (leaf 62129722466349) (leaf 15935667331822084195)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1208304440598833875863278518376) (.fork (leaf 1010224360840251973481186525208) (leaf 138001260044443))) (.fork (leaf 4342113) (.fork (leaf 681) (leaf 66528440295513)))) (.fork (.fork (leaf 62128917192783) (.fork (leaf 124805778268291) (leaf 475322802985))) (.fork (.fork (leaf 4235779) (leaf 55777923)) (.fork (leaf 43085619283) (leaf 53746059))))) (.fork (.fork (.fork (leaf 54428711542787) (.fork (leaf 4424141) (leaf 138005152948451))) (.fork (.fork (leaf 40133315338245) (leaf 68725987057741)) (.fork (leaf 4555265) (leaf 99513654485043)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 18144022454295) (leaf 4473289))) (.fork (.fork (leaf 102814740209691) (leaf 56711925)) (.fork (leaf 4555199) (leaf 47245819920)))))) (.fork (.fork (.fork (.fork (leaf 4358465) (.fork (leaf 133606032564323) (leaf 132505178579089))) (.fork (.fork (leaf 137997098901611) (leaf 1158778375661147563935220793428)) (.fork (leaf 66528037642343) (leaf 100615582834823)))) (.fork (.fork (leaf 42414448713) (.fork (leaf 53401953) (leaf 66528306044981))) (.fork (.fork (leaf 757673105447744466510940487698) (leaf 80823165411331)) (.fork (leaf 16512158879041675419) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 56498907) (.fork (leaf 140200551833775) (leaf 124802288148579))) (.fork (.fork (leaf 133) (leaf 54483429)) (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 478410187567) (leaf 37933755179011))) (.fork (.fork (leaf 131403384971311) (leaf 140204578693311)) (.fork (leaf 4407751) (leaf 136904835899593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55990941) (.fork (leaf 871577492225609515379708264480) (leaf 35738221977645))) (.fork (leaf 112711552966797) (.fork (leaf 4440565) (leaf 57826173)))) (.fork (.fork (leaf 134702322065461) (.fork (leaf 121506840682651) (leaf 466194883345))) (.fork (.fork (leaf 4243813) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 139105066262651))))) (.fork (.fork (.fork (leaf 58384765) (.fork (leaf 1138976170883411369896294056012) (leaf 64328208916533))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 1267728283084220669928156954752) (leaf 4276531)))) (.fork (.fork (leaf 89619526868995) (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463))) (.fork (.fork (leaf 102814874558491) (leaf 4342033)) (.fork (leaf 1104319288916514748262167855166) (leaf 831958574674831012416107118608)))))) (.fork (.fork (.fork (.fork (leaf 58384657) (.fork (leaf 72020360470531) (leaf 138004481400955))) (.fork (.fork (leaf 4243757) (leaf 4440549)) (.fork (leaf 55417431) (leaf 41743278143)))) (.fork (.fork (leaf 767577834835439091427274178582) (.fork (leaf 84122371432583) (leaf 53188935))) (.fork (.fork (leaf 4334095) (leaf 57252663)) (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857))))) (.fork (.fork (.fork (leaf 16512123694669062235) (.fork (leaf 1010224359954776731096469012504) (leaf 56335047))) (.fork (.fork (leaf 124801751228515) (leaf 5014111)) (.fork (leaf 54319569) (leaf 1242968575345848894931856703606)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 476665144109) (leaf 1124119076801887445271303995462))) (.fork (.fork (leaf 54628696190) (leaf 132506789404873)) (.fork (leaf 55810695) (leaf 43354087511))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1183547452611514839356069363806) (.fork (leaf 440556167885) (leaf 29140078338053))) (.fork (leaf 4538829) (.fork (leaf 827006209981051255601953849358) (leaf 472235418401)))) (.fork (.fork (leaf 4440499) (.fork (leaf 38521659407) (leaf 1134023806189564056888371396682))) (.fork (.fork (leaf 4407707) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 137997233119339))))) (.fork (.fork (.fork (leaf 4211027) (.fork (leaf 1247918824308831417896466317432) (leaf 4243797))) (.fork (.fork (leaf 140204578791547) (leaf 124808731320451)) (.fork (leaf 116008879808643) (leaf 452637237995)))) (.fork (.fork (leaf 134702322327605) (.fork (leaf 69825498701903) (leaf 4972590))) (.fork (.fork (leaf 4407687) (leaf 53328528793617)) (.fork (leaf 911196409186092210184164016176) (leaf 4538781)))))) (.fork (.fork (.fork (.fork (leaf 467671458581) (.fork (leaf 141304358969585) (leaf 16404006515675783203))) (.fork (.fork (leaf 460154348287) (leaf 138001528610971)) (.fork (leaf 679) (leaf 96216999387271)))) (.fork (.fork (leaf 54155709) (.fork (leaf 1143923699357457876775989264462) (leaf 4465183))) (.fork (.fork (leaf 945862961526514563876414799934) (leaf 118210990497927)) (.fork (leaf 53689057392) (leaf 455858856691))))) (.fork (.fork (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 42951385169) (leaf 119310501748873))) (.fork (.fork (leaf 1138976170883411369896697168012) (leaf 4555249)) (.fork (leaf 68725987057749) (leaf 4424137)))) (.fork (.fork (leaf 16476112489837125755) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (.fork (leaf 4292929) (leaf 54712833)) (.fork (leaf 4309289) (leaf 137997233135739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 4391293) (leaf 135805324288227))) (.fork (leaf 42280214599) (.fork (leaf 4440541) (leaf 53385567)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 53332555735117) (leaf 138004750229731))) (.fork (.fork (leaf 4522393) (leaf 124801482776643)) (.fork (leaf 931005867666333557035696324664) (leaf 478275953455))))) (.fork (.fork (.fork (leaf 7147429601283) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852)))) (.fork (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 762606125262424593148619816980))) (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4506059)) (.fork (leaf 140203773255855) (leaf 466060649233)))))) (.fork (.fork (.fork (.fork (leaf 881482221023039860632889884708) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 451026428647) (leaf 4473337)) (.fork (leaf 4407723) (leaf 139105067032699)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 65427989127267) (leaf 50064736314))) (.fork (.fork (leaf 4588003) (leaf 55237185)) (.fork (leaf 53332690001999) (leaf 40266702889))))) (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 130306960629963) (leaf 911196409186092210183895384112))) (.fork (.fork (leaf 4440477) (leaf 57072417)) (.fork (leaf 66526963769429) (leaf 56154801)))) (.fork (.fork (leaf 45099130993) (.fork (leaf 35738356146207) (leaf 443375084243))) (.fork (.fork (leaf 57990033) (leaf 4489645)) (.fork (leaf 4522453) (leaf 53286355050)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55630449) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713))) (.fork (leaf 67626072694811) (.fork (leaf 1267728283084220674327277469824) (leaf 119311307448473)))) (.fork (.fork (leaf 107212249784323) (.fork (leaf 61029808201775) (leaf 4211019))) (.fork (.fork (leaf 127008827564131) (leaf 46574649350)) (.fork (leaf 447939044063) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4555237) (leaf 42334217674757))) (.fork (.fork (leaf 625) (leaf 67627817787491)) (.fork (leaf 53332287299657) (leaf 461630923525)))) (.fork (.fork (leaf 673482905652448238364382052364) (.fork (leaf 53331750395921) (leaf 58219437))) (.fork (.fork (leaf 649) (leaf 30239724216359)) (.fork (leaf 139104664461493) (leaf 577)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (.fork (leaf 34636696870927) (leaf 4407755))) (.fork (.fork (leaf 112706183602251) (leaf 4522395)) (.fork (leaf 56875785) (leaf 133606435217507)))) (.fork (.fork (leaf 990414902064898750246649167888) (.fork (leaf 55040553) (leaf 4358443))) (.fork (.fork (leaf 137996964618331) (leaf 58384737)) (.fork (leaf 138005018534011) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 117110136348821) (.fork (leaf 4440501) (leaf 121510330736797))) (.fork (.fork (leaf 112707257475149) (leaf 86322064891931)) (.fork (leaf 1010224360840251973481320742936) (leaf 4366867)))) (.fork (.fork (leaf 69823216607263) (.fork (leaf 443777786579) (leaf 124806046703747))) (.fork (.fork (leaf 58039191) (leaf 4268551)) (.fork (leaf 4211031) (leaf 119311441272983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (.fork (leaf 53762445) (leaf 54429248413699))) (.fork (leaf 4440525) (.fork (leaf 69827109511223) (leaf 138005287166179)))) (.fork (.fork (leaf 57629541) (.fork (leaf 4506057) (leaf 120406926254107))) (.fork (.fork (leaf 464584073995) (leaf 47380054034)) (.fork (leaf 4374849) (leaf 125909316690019))))) (.fork (.fork (.fork (leaf 54843921) (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 58384705)) (.fork (leaf 130304812884013) (leaf 34637770743847)))) (.fork (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 62129454243913) (leaf 118207768879239))) (.fork (.fork (leaf 633) (leaf 437468783299)) (.fork (leaf 66528305913909) (leaf 57432909)))))) (.fork (.fork (.fork (.fork (leaf 4276569) (.fork (leaf 99517815234611) (leaf 119311441666201))) (.fork (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792)) (.fork (leaf 62129856897071) (leaf 16408563441617887363)))) (.fork (.fork (leaf 87421711769627) (.fork (leaf 56515293) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 4555255)) (.fork (leaf 127005338427527) (leaf 7129))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 871577492225609516479219892256) (leaf 53975463))) (.fork (.fork (leaf 4473333) (leaf 473711993635)) (.fork (leaf 103916265447477) (leaf 4243805)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 56924943) (leaf 49259331630))) (.fork (.fork (leaf 4407779) (leaf 4456849)) (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281878,120139825651606370488344,105665760641232717844510,4376341768697282874661108975269075587139,64095750325580225478420028559436,3961659608259595000986059673678,14383355602767951,127596536630518583382,116292382422731106390103,8451416384296620163979120730,8448998237527640862274719836,8448998237509485726276882525,8451416384296690532723298399,559878120757257931113495510918467711,4376345500660649946568466981563312214149,147384471696,65881030035048251191742142430974104,8212023098997335974059544730,8313575523995877288760840356,3347527697054273456135469600934,3822993396831870252159535780007,36775956648,38386765993,38923702442,40534511787,43219194028,44830003373,45366939822,49125494959,51273240752,51810177201,52884050098,53420986547,53957922996,54494859445,55568732342,56105668791,56642605240,57179541689,58253414587,59327287484,59864223933,62548906174,64159715519,64696651968,66307461313,66844397762,170744811715,7933077041195102842633949380,1901354979526,1907260625095,127989809984170758345,15624128417435860,15575371702440149,1038482444534174224814296,8451416384314775299976958196,303476245283290184458277113,7824191961460051536177631483,2414432684983263628590879497600139828944789905182991,1761687081232,146312696081,170726461714,305741993610885359085577106872766697747,150605435156,145238757655,146312433944,86238722273439383881367815941645631050595296612641,7824196683826534405822845219,1742373334908354721985746282562897027502374,37971087502987729356439623719227690,4375833734901530607620329944518863458605,118260847290719539503,103009051139467647226160,121467608145554379062,117432083801528930628,252573684006177816238196290913606439237,300707184746433506198922790395136668961347834197,8153984033592630577723019608,106551312390378294972761,265865153430275555696232120871325012317,91719977986751634469926901208583196203020626432356,1840079802726,959924146214113622600290664,539513630661157004796986416215200107,543083334751399698791601132441538925,544868186796521045788908490554708334,328339924373105307060460657119346495855,15324652449206646,1797660381561,1803565961594,15320253865824635,1031704150026294503215490,145237709190,1798198038920,311057201673539447808240220712296157583,148997968280,126769088193474859418,567164715057864448183450861143331229,1846523040158,1852427899296,121503641340619854241,1834710438311,306806014093868873628156406454549713856738529706,66797251107861335191704340107698,1028742545615871454319032,1022249291701925692150202,3387146614605033934805225116091,15223485031092668,3070233959825051595825392325053,1786386158014,14682447462109632,121467801659600867777,15474204284391874,15421421283807683,148459786697,123125328636371276234,69235813989854400959545846600140,126764729727234609613,38682501290526603175637321275183071092642259,4721985020816235739213540194724495856087,730416145139295392617681729139864373028979547398476248,70581075010332554258768285503964,1051739546661867618931168,567179788214572678761046820105851368,147386044905,3693336544184603115,4615343940339763719919879950828,15219074636550639,225985959985051634747715398348646781425,1051739511868956834992627,15025548778312180,126332331384838099445,127197027064102097398,199394179373058743697148950166381138426,69927305056287634861903425376764,14928779943711229,122296565148254540286,15469805701009919]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 11224783845950366491839062258553885586651437165241774166380377025584923554033874568734864557092881864216116657998187535596221267510049757487889253831888154116478314284137207488170922135073516768019884044022042320821475558560954692867259902145209955598527349850234902809731311101160685999320367067962499144060955528573680117283660039478865436504091154741691715001510798570351806394511455505179871315417541918584410064721628980846824528041397048093773005512468240392770950621545243978825982254359657677583056467297613383024463968602316484953340387410043314077285832850316267913975915515801030582940156788222293850922510532448693518749804541252313877401651212638405872708492282125096148089227849988461270025768113475808653696195757158322479622582046468571081821860471499248953780074436684823691456621263685939951591691281660774939791376643578387209671221238923156343248494330255954584353405078607063982970194279726142030547515003045696842400747532976471944578051760463704569749345527802064143464695411536870780833960098981252121252141488681307866372376621227267403356507563382953310406799914401571675461006767606192442620428371970572338351859753773306322452267906266866151742655150820575852485446510438774087288516327722153327453955559673010223020768138317305865855021373747576934984419744659664625604123885865546741832418777791247872109702618048208320371792266805633369251993936660743139999879187576437261059215819682361598517474757297508367947891128138117264084527013108814623031087633120227793772737244274933751455225208995422888251740781578603966637454529369012411630955250839588338335312385119855952485230733267210801336278950628895198376997922221262032183541129417644212290568882003593377427859169158028477396602530106925770253888294724402209437218695028373767145149580944124312982013384186618454832589859766310117537471277106095492300763500047940498473199680608865628167658972449828914536446118720088586602788911565700078310674621376862887098982245195565823090353877737540250334859581368364737418989046888028735733393833520220718423505701866453217152198174128323516338655443529277526953509892617131523224514432530815925274040463529722635391751869101167455354595997310721343013321351125027354615819857102234367583339355911830678068374909016637656847714035010305849386110720222702650358347980960188789120940661977007674694158771409891357044784826283043799784135018707754585955352653816888726987352265151094107527136797531122352882733049002352194800325902538339248033814211853654935482139680076167827413974709469481501603052179689634344824859719164459573269340905535084959834513553921184199301313876379152460156023242115511680445036908225785884100938293058907399281478857462415444492394549023952885393802403470462275065446387055569182629563311626760006372805753732581317056162827893389953795619619738852657490574208657927049873649085867373480013265202176123339874183515967628609473745368792848097895135078832829308188080737971504921563450044675290521249769497261892593390323994078058855958378121867762580182737233499881088668519716320842160797326668232931975943285476589553783886977065159426298040831045421030744231760809737236652244987245423289349597211504135990618572384615402069263730317338337908156917513480540909060144172888638035074767742526367386049299157194147116983121226548857136648696144582953894268693577288020048294128032892823862641066)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [127161046494980149774,1051739115552189626389007,8398524109233535368553402896,4435693453753703026362570554606297911826,4479558951170266225448576537063611011604,27585295333006009325259093646643733,305740289611161949215212099532488086039,128386126751916298788,8451413137669663191098036775,1041729071504341245628974,121503834854666342960,126764681347112178225,123918058929422537267,4971874301383395579727426818612,8451413137669733559842214453,127161042247548441142,3367337155829698736964179202615,90989004122520579011160741663113041916900956967482,285804384960600707011213509683399037508,69235813985132034476676201386566,20402606666,1870148244043,41945271053836209382297112546185805,15122317612913230,69907439983678096490954147074642,3268289863133308068728265839187,70581075010332608579074835452503,225985960004830868458990729612585734744,20589403074207529472151292857833917951619998830137348697,15623750214062684,271179793743935201531046476141237637732,145237971558,69235813991036703948119510979179,4736615763168766612058005986942802563694,14730843690865263,86176731763,69235818830280045900932190638712,549169008486529847832570688017601155,147387617924,14590089022247557,43893531317140859200334999466349191,303082401606292808860307489078749958793,15623756119839370,4736713942984869075854294350433337348747,46710264461,148457951892,300614889263531903454988079865652624839596413598,14827588903342751,1045270882404120682926754,4377674729290289191532623603213304697514,36696158793412051756081438883673414190600876,38050785728366271037101402263578884196897463,300704310045651759818437364101932021663586685626,1038482426519775446143677,69927249525980883532012458185407,196735561082546016637584678490133959362,1798197318339,1785849221828,142011306693,1051739561584473791107782,14179337922351835,64578777929998067599363836842737,305741993452410899726924217510437196552,1845984662282,1038482372476579113145099,196739374185455023465907422772568724236,1845986104077,1857798705934,2579132422782734257734509534039403179890805988987673,140938351386,42269611266746657269405941041074972,117432079554097222429,1031663868564554741027614,271180036934751020713509114522490376992,305742804907268296669350351100885472034,1031694024579704590013221,36707436011432756142875011244777478044095270,36843219267795362675362925625846748806222646,99063206711,4391787066999378865508989894490392204092,30506011840789485154589468643824447,1742373334908651827594289330113335296168769,64987088914085874998857036829506,8451637450077511537241461574,14836409692427079,311059554541992192645243296406311113554,28052094519704157749233610829226542745906085679130282777000076758233486184,5988528111917359960012284048749712886423139520675537585947838829361546440814793592,112159807061185119556473,2504638410930206115896554092266696118506365,69453621983519533277166187602047173969007769983717338470504853870435802005126688961281579371756360644,6525033002750839411295750286916741163515593932921657099413755286109277681209577509072100928382766849104137230231588952069479158166027725184032405537549645665928166347744,11870710826225147185385977361943285432942071042184375724373991221294872692810907765344864972575080587791268962513514702556813570102578064931636545010280797183]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 342734731940104626606382896074231803639589683479101766336426068201296279257532690251832823474285107640737813191178293842159770298397686750194497032614213918618651180898976125321156182217411636414129738209782318323637567120706015021803975280094738059786720596950281453965460894976479185847659973093049270862188339882497605305080288425734672337094793667458585596706688048256352624430261151655968380211308964545303056711008103228499701507139234869592302655962533635832814814438379979347789936452906258883053619148925773666168661730360836069539432369729271707914305234185563585239227231426541831941624615879546533584214768585309255365261158466634961783263911993460940116319776586651489218348403045447528553587147092118358032395487301144419347729857018431230741925949746608096397420458625196972125919364871924076841725520379116981065485178257498796858412899562338489315678545263544903196298381066334698206500297310483569252838040628753176440253557685441509809650566990404588683823526109977865517981497361687817088275793478942487434585541268425708809202924683475830717485526066990939463004271606698388441948686371940182232717015923561981442504529455284702861389987237508239296853436455871957949072337646528500621841911371490204247821888958946925739801990603185205765522531864115511279195907672881423735555562300842260431399858692262294923408735777699790621875654791956597421878492534762408217737482041720748336154170914159643578844362755724968867134098176022088042074959113837114350274154568002880169204049636583500024475045243556834061173723714525880602055964027601655905338054812876225890516223179416027159727991858605796821635799724156616203594443108368615477165492096227335675841975395794519017975164845530075101477519358461438064835940123776346782452693831627556456259318793030628790258337686586280830533744481443122174089877884807949693123830809362852833629662720071080426689527005534360572424965461798637632414791103444890698793796632212107356982032097084982825427993458730166602096279886608152971460875593607826534235141134860125762205096227402053469377649662533209655370262674646419718664413311169672099754104434426232164110187251224717181033418067153746282447596297415938169200710028647581910826609163729805490135575116456945756687083874802960416958232520824189934651941413767110573722014363662169876839470345440466577183428129306905274122740459037272243979193367191480548223700907848072095358470516439652673851421261456157197460695971667287984404206622519944003896796118902806456106189731831500845544413432848342553435911257943829429199396581077137336666134492121737223534449578367831054365385358394480085496656655371899471971613756904723395246633888785963064188162207206394467567758935553197288346420762744649845827800629723530121450414302527632139861480320894179943657014423597632947748209461309674074529724634608778654157516970953888176747106232120466229897152508797683836692233050983621827562801575125530796363121799473541657170581979245505037945483216767640332731083175857590194801655004815561040131213723254535258432534006998057391818617041474374471537362673320450593134816105741285373770716142866295324291013939861306063138029987073545819632256035588981)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [316485544797274180443555514090550505876644370156726725043390645117387661708248070963363233494040552887767206075667661,2504638410930206115896554092240310257161423,4391785119888056914948629195554268746964,7879807271528807347859330265,11614021588820794455388740058543380800492321269014600631786605221095,779403673989005382328854440926159830301278270973784784040879525730854212878,36957490332997275141724112059820146973316377,128386078372599272734,36957490333646312249040965513386459014468905,8156659550091542019687159107,4510083166089605104242175311648628249926,4539326181996873253446059066974795830600,4553947689950507328048000944637879620937,4568569197904141402649942822300963411274,4583190705857775477251884699964047201611,15276268031677775,14735224557114706,4575714142308998702820921644375,9833197860365142662722582444608522269206364668666198791520,36957532869591214473665751888778700026647919,4338039321449963725856814863728,3961699507091521129016755230067,4337971620718603565688125330804,274454940333379726998607227,37971137029051781328765050830296444,123918058931033347455,303467979844908465599124868,69235813991036703948121926899077,8451637449356935600889206150,196735561082546016637584682889254311303,3644650234838908657026756777352,3723878398533908730527935632777,37970849813664483375029323816408459,36997363477330665144080504037938572,24015403004543931401038843736167821,212686865177129277677183714539995567502,38782482959815263049639250856088976,25962752021862809743218582783792529,3961659608259324778411347678610,4912437462133768681051288769939,4516285764802221305012859180436,321692972949234104031969997296585807253,3307908780684086572792720856470,2693854246634682870958395889049,236621000826574076888484617188686304666,3644650234838908665829292250523,3644650234838872628229737813404,3644650234838908665822849799581,332327446071478709594743429250420479390,3070166259093691435659924542879,288462110706147077643479683010251003296,3723878398533908756920509666721,4516285765982939033117443495330,4516266421989107470946063881635,4516285765982939033116906624420,4635142517454610866992379991461,4635142516864261006841076127142,4991675297235325671585865274791,273838817444890227954842297307277170088,4635142517454556817199781778857,3723878398533872701730916668842,4338039321449963725853593114027,3406956072347351475513652417964,4833217762395335503453114078637,3961620920271913868842934474158,3961659608259595000986596677039,3961659605898141536976525071792,4575694797429831507103957063089,4575714140242945341170752361906,3367337155829644687171580990899,27585315112239720600590357585597876,11107018054345552226680508951688139331301643703,10527187777519456040206032219439163946605876664,14735242274248121,1762224018874,1774036620731,1810011362748,1810548299197,1834173502910,1869611308479,1881960846784,1894310385089,44947780779418154409083135273932226,44785719597174923942692205560665539,44461379309302662587322272380753348,44785977091124784314196519618745797,45434994447018386152554990564087238,44786076203709068153779755927016903,578212002633638396551788109022762440,42513000181990477314493308056507849,43486734183713736334517103643923914,38803245693227757678421519636638503999542731,2918428407213271075427887035313955492238796,356253467677403672176368504069425141197,146312369614,146312959439,44217990394058842542234905365321169,44218069622222537542325996582737363,44218049870799285927118155486926293,44218168734806821381909232891008471,4331965884616514659564781777939880580570,7883151592712914041070687709,139866052062,139866314207,2836760639152245844196677129530331121489377,42269690494910352269497032258491875,42269789607494636109080268566762981,138791065062,138791327207,138792244712,138791982569,138792113642,138792375787,343618012935360884847644034714212701677,343625801717446971383782336996761867759,145236923888,145238234609,145238496754,145238627827,145239283188,145239807477,145240069622,43893095480028267547037878207059448,43893293574614250444038526504080890,43893650181148394655126076870432252,142549751293,144160364030,43324296566136544131451198107948543]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 29068292325642760062484488301051144274534851943097258857902965375732735202079244350590359956284144770575666588134364058929976025567815700421865871359878330826895230535224969692401281593813756841715939541744435378865071876790005304510959733035788824859049233443322220713722392654950884618706697294392733171638286300347703813634386471091656651837788433394942804177125219890298461022330858370770777552757952946521579979928130864794362928119765895101461285870588984725761948310599274472734229498102591588863706281476148775243947314435886434198223861080543760790762903259148600279779591389919121073795240893383687837842198759493906430466387938818391068357993807878393706009931741545764621449933712496957471139412426024640115253758396794662300877120488962812698620486086696113656600174671596866646672933265124535622371597098521313638218443400084251563944572727710240492407670591442696687301741306885255434968259222558692587691666838967900350600221829119111045487381778002211786043734728326960463887111792227480827237421364368956050470663763550165145642236545248116440528887528783789425481644388612498868680981754697266514540610507171444242103814757957534237239008287747930084136395259874154588790079374364747201907841627237494724814366224213883721591533398671357017943306473256326643959125715934165738058567161930270075999618014843604358678544763330776172944628555897661090093510140838556516651486289165261164216388128683279742919271040149334210940874241464764141681110129977666670253631129342532134628881090349919346897914761851468996342850653273137396607725860744518857298046351253916450439917914101065075469768420768536987924911268701606102014682027062516294770533819986214196341168434705435128260963916161467246897220076270721806192423141963733442598878896370685666226140265319975517491134140071033437892925685513153023815457030592616330787634420870816672115931105423417066186271048209651707841847511963307725434011168668102921520367905239889354908907339017080145711771424164948403082282517846011490312795291470479835788888229669938846461232874433186779182623661579533300597586925930003658167643834038957455128226660733409057695536534038986495076984767010963776793713332320353265860298833380718765730753999249362910257985944509551207083110194444189611656104119560457173980351069469004600416844492327627594453253756522647593350893894448211732182291231737695983766209951111390490114218640987061689867683723195832954135969514804046098406449179292186732330120740344233466807170171621505996929824207372795519013899167164066468311101209822485061986470349319903990036096399318518282663702219104396735753928538397185834622677046188196461783714622743294006026472333761457141609134816942134692032884912485658263419213784040828903151332401287808019820666804408473226487323426315083693352680694193645056893759692142618025882098010783558849330702636528302545201678368836527253739478228466391662792461064020804479093630225935517841007926103148985112788572782675241682142135177328096308854518295931374321491766184740847364525232208940941127153543836779307373846079182403406474113589704703670589000051312399317479464408738928860153408173957169776194473029422456647048191609630459787854403456592126782971048294054878065796551579826875669736787115651730362982881545623273551589779658716041330717875539635670836037617538567340)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [43567685481380364176538565123380736,147387094529,5437267208060006130627993769475,44542132587345121000604190248211973,148459918854,148458935815,148459853320,148461032969,148996068874,148996331019,148998166028,148998493709,45029286778204909359192795416761871,140938810896,140939925009,140940973586,42594209048568778996280188279068180,142012093973,142014453270,142013404695,42918648374063510722972253082228249,125503519517135869467,125539552712201344541,126296249811261003295,126332283006326478368,127989809983096886819,8615846824533484254498002468,123125280256248845862,306680969643900299284082773380407430334061319720,306681002311007523753596387750067996978967582250,124710789224084608557,125539504332078913071,20718701016606833946124345307835436659950225722768987699,125503519518209742388,125539552713275217461,8424816474508384708024342075,127125013299914675773,127989761602974455358,8533633080181671171888518720,118296880485785015874,121467801658526996036,119053577583770801734,119089610778836276808,120710959421247788617,36456607317853687880333414295604730815157835,120674974607915554381,120711007802981029455,543652193074331871110774166021543505,2463369306589456000296122675194262613427158792640083,2989202495997901782236382872346539223782998,3021869603222311874728866834659988972082777,27422946905149825990960751887619675,304413576891686011279253352534727824993,3961699507091521096030601090659,40080557174451331428278888808519268,36186334530543126292360011998664294,36186334530543126292342419812619880,25962128096456232452716146101065322,25962752021863695240988312292726380,25962752021863695186934120842270318,25962752021862809743218582783792752,38620203875945421084130078857467506,28234342353514140914921465812194932,26773998937976215624573411356120693,212686864880023669134136164101726901878,36835133924361464179372770690438776,40729594281769365617581106337093242,779403795321929420965303165264967524356052854979074974616083028019633034879,3005520094411442905564027346306787143685761,2983742022928502843902371371431153978152579,3016409130152912936394855333744603726452357,3005541367739193020033206469144709516924551,348271771372936963457483504523099313801,2967408469316297797656129390274429104002700,362234994638955640049776236956856424079,2967429742644047912125308513112351477241490,2836744687442572381413774947629590805649045,343619473387689757902320179812118107800,343620122504025238450773837215376676507,3054520755248058044302753289776961766135454,352924069358184169012646829234080519841,356911753345538916631358250414921553572,2989207814126987973786964487987984642774695,348937034487164901942389065456498054826,1366734175297402195261932015607700364072620,212681753306747125441132805437084669615,2447661063330048512720323292452462393105861654451894,19721992341941682805469672339437155862404489917459699388,528804409451703547040136027015583426,2381541227160701566647584386968103480880569019111109,271180036964486970131713954655714940614,1051738321682768973371086,69451851455214804730135746549457,2899401805367812419418118308357232214305085141,1200322533848503397653905543565075848527577961305216734,314843668570594936916518883328865733766395893476,8478009210553279853588748008,567164715056655078543100153860986603,7879802549162324478214117100,121467608145554380525,8151546701669182551683340015,8337787474496935696628675268062575897940900974667487090418,8615847119681389467405227766,291121621600943313329662244648699139833,32453915548341664379848678221158138,37676166691284854024909020172419562482013950,36711272118320581805234073728503995969935108,64551319513147369593760334845701,7965365632176601307259180807,30600755633355940208287539752824830126945647043871465400009338703879653777072024459029,294727666776302586936353454073241758413459920664,1051739150345117590460186,8534839054684247048303482654,536331471165347983835383557687187232,104664517549140846507665607831056818354871584518591917190354723,346273872907291947653019630327359215397,233962301564954213651421278132505646886,1017796322570415821774348220733730021187127873902843687,33102714905885143372003351259256616,20581008925592790098432349174292162950700311183783728939,8533626586927744031986620204,20581015502350256088817641098981875265951014718755936045,300739710484288531277291737538220368965737846578,70580908382810644895949970020149,2529137504543194253900765099581183598892506882873148,14273173908431348527363648321006372805963388735,40242687687381390667784776989448001,2989207147565264664949718650439538203858757,317876188718921790901629088863432749535462856518,8424816769656296485252339527,8478009210553350222332925770,658560318515705160008296009703722559315198462221195084,4599141441807194467726730384687411337037,1404067682865635232410713504597366716720362813429361222193616720,22068053988433535958433386604140369,8369199393371902084001929042,2529138307680374873697477509778759247929756597983059,4601143073197098299838614790882188072788,529029348126754341461529853155186517,528967173823801500350312576574396247,124710547331526498137,5709426375457708534737918261311408079726876528,96069313260510472093827880434746466439610215868579818465146322657843059,1916619180667096994185319697409893800613748,104664517549140846418391837670790804309001346279196181135693685,508483306337283484641688057253081839302019891726226696121080237159153296767348074372026223929047000389513,24096770338326856064215435665479563,37731153544924371999122804000906964321808805467823646129191489342912254086960278479166116465864392091261779154843,1041729107541934894618524,21332300052440252241552830420122078134414242550391871392,212686864563096509901100008930368526241,69909257002875335211928843458469,35992595757355259388912373816960181220775846,35988392737945799721885320467704800186832815,317575187612870112220614495807926323151355505387248501432222199216848342676290345186791998232563920513962288198655340845764737750811121632,69691379555961108270352457865185,8507248038050211569595914211,21522545935287483481728521105345966496479398127849534741275124438273326917203986433530250950879772803405534333809423593430886004611582098409625599]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5144371178719474432861395666821465543824298036862768531505455540271134661911141165091739103500280756408959930686009424173182139711506852662827323218244948957593752095216510641507501188249848802874708246736868788491514442009842211011666822763363357840503656558398415174384954376438899710851000014242120776732973989917904475473533979972173989649882271847158065662670705244860861964219630589683009640324368886878130447337799056583751181578666587736291125559258899187077146758624753014798685107904449324270623597638548206429593936778485248983948069127277926624034620644825243626439402420631761116042653097165275601010992582525674103463366535684488403256767509684553608016562284403274798035703775855722887252281372496304224382034113827694808736733766152356656906006155769431718173796446375065074698802223283605101632666306152355725732388393742304081664582332375435052954545811894683816740291483849658381029052779712938457373338086218628368108255747946309983413924939023614313141652141626107385846670447085737070438536729541062607776154738678416733202451424185186944203847383846762038773248901818096327259073334516169239389548034272321801327710919565238349271249591527897456750565284510165029330777051993951932623321625142065690440748162964627798716714498940440693606988475254627532771917223037326719946507070288754014290855911894252103135239709494792848438592336787116469178231377282340510123304872643364132698459048175083867876369395765046020160341660984966750309105009067562620489144811450870445377844270028266877274541549523798070702865637456033602971553170395425454862563387021667270257620510732834026533911396080949224149758335541021349396708847313891971378296714114643554535672596355521197496487380487436535853215723930724310845048525003311617071349404671151918958892172066221127492710813717664397689898415169657625472626621498582731833961408124087625830695083905593253155006188288177475784970702980886698821583534383833089713260548915424143387998400342640603632633835410949598596900793959921437384628518672601762600777051029312446943302856696551691652857842710965465244128943389495175006547770304181765638252038076427059161237655605653552156352612724365669333320240741230321996623717575114347451719237344565787405542216741928251926697331730686487697220644993359454485356289430380549843492331544662014700686619780226345187224602156738970890462833043307306743979348205604652640671232349798364189058836459002868488902330617527951289939044436436240577728046460510786497171396804565078823041006145058117870291798465096585900875475446471401450571217771633060051623234484024757311436739067036888378243584173233129218876849736246036608344805075750682021819938831970402364512145262916240273614251457182311334253290506865225212437922282885161704936986252781970538133279341652736110213299216908177998488076787503746244036795394605149980584803225559460734606946790193717236251564676287950335263252999116597670750155043965377854188326980966591310683882925530493943158304096765997701436141263276868015017621318170893356042094743143308011564676126835294978029560377679566680756761069887797749783828037719898300091026327432956114438285962948552429936623769033046462912998853205027136221576136314924249640989581584500969783950607585579783823865966678466720155269852529905415629728268736804778281480523104250668792198716748352722481717992128452295594065111277119833256131739948145862167725027374174879013790706548973035062688)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8507248038050141200851736587,1051739150345126180395048,96069906937343759974831766381467940343147117207918697803508998408869943,29856974723800044138110248872810552,567245862637950685594807562069448778,4571769440899307491801961232876536535283,11391492407305896442882764830329341367921089474029659288993743870206,7871567611459873001557228242113806001822019005800850102592,2529138307647707766473007996164389587363111691721025,308768000409546273543840592496211931698878585190,30506011845625926320801134388353383,37212347225488673046169250783704547504429417,309093609840020455417081057645772690457862329117000553922324799538192413491529196174621674131042836746880784139393386,10750195229504924530900638385899874640948468080,2553625111140436626084665867637398958872949,28559851377683448706738260313905529,364890610667323539171432352405479233914,169752217435575359644756891155406678280929964568367210699135,8315993670584956700441745793,43893660031469478900555529853540739,233962301564954213651349202958898174340,233962301564917945138746883735559313797,316485093822031923636392264989510646413879343003778558450964375852469995487819462013706651460698608962600491395684743,2579199332930313723220122694650133339585197314054582,721433389853291330624526278167549970883357546134739391,1022704966094704507959765056701414546211568955770027225214116083599451776754970082145063770567,1425322148787144018194247276464887249551611570833319905354553933570756169291326315310699466761782319826178688158497969447607478622698,436529265974436049727492719918845888378887332494769194844821660698252488674861916705918490399915964945872756554040897742147258585304919663002293923604263301126958132517002123775]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 12403175325068758125017197704491907742957959561083325004495909441904044968191597900883537068208207456119152813012219659295519871598204191204936814721890075431188612130018492477358925567585611626885951953815486121055949319967820908308251483851989274344559785092629722110192569709515370829193591681181886771248829499116306352515766560693440550686298858663839670991499212664551155280565826661405869252461325529368285059764258435865586012469526321699321366488112293964886375228316978053956321721223928797939826157917537546240018207168423245005109255493181898747756000702400817953382673701100758323981757064905986274386433590461633422206348187620031419499979233050839983458916117568957481815780365995739599587902873830467668684817384670781659180795786968470273967787023773368299442380307322665396257256874353249438829775887305380044667429907479504234591368913587450402059155137331009715636780760830649897191530881786568946303226393192403820197318951133301065692246019569695851336141088016110867945163136809339737528774707299513117138588167561928256796152588818951225966221513191877215798128372486879708206247793997345730026227428723180302762479135841821315835247487753073852956384050355915929102669461478156535550730263021778018408655360198417960575606265684276247627443040665607231377108835747815755459049119169606828437008492231333631159419368283250433323281388784087103380195626519667440723175989704518618412284322106337437433599311766182308273222511045957157313458425417529203731730616094714142724792911018733873622366531967128544741277905460786569989955860185018253959340296793519893272622610777521943811588939985433244406151908305561087993591252980097356250809919487269919844851852344720442217955241975803208726116848622462874612061158003054083378395869114205356500704084594921259183189840456942776007656694525529090126549002530386713356623418240128113366427590670213775260462657194400785082079898321112924043358491719722319221734437277265641836201363603499025196897400073543970790329530965042413474029134452672113236285514116711209803446356547407509828376733516645237826100732024479639953241343825165317734191317753689658108200874520239793883453160347197856868241602332800445538322191794461496834167196402808729827405753144611912177582026936225260480660967435014323807710241795337745897055802244901208397540474928544495855371433523860101794205709678939391919469476258245110546110638380894387246184038787845090854212688675585219125642298357935949832439544765590562731502583737084248060242926791268111127591308643659583844205535706838754173394240790621011592775325637952551598546251188419588296630876118820860368018397774636733368035175283700102052720839105856734999556392816246559891386103630189293605649782587961871113845340724381323832120000839626986885166827038164133016604454408927365663656437998203443669718548904393065798451703089722874062804212042707442038285596919311549183645643849768723264915971974692239591481)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [27098418445551757512288463173425781,2918428407213271075427886747050593991695031,316485093418338085545615196206822684093416231195256717100716273396766827525139316426192184704191088708521754628299457,2814918764644071367138012425930860350872258,64551319513147369593760334846659,7880733741073656191928867524,536106195751264281188677644730866376,359574915797101804759550279690024590025,69451851455214804730136551856851,362234994718233369408034506071582579414,8151539913789796376506342104,36707063115356602951859854686460380541197017,36707063115356602951859854686460380541197018,366887292782708737477606301156369898204,2967429076082324603288062675563905038326493,302790669853554606822481183407379180788742462177,35536663516926800410136914683992802,757343214718162339792506092133307110483648857649289959,317867902244478330172398832519661052210325756649,11182308752472019236116221587476097565368596702496025221871,889033276969251199371915828103569751561429202558917365,2482854356379633701165256825573220401912586,3021869602897763608088399082635996689439500,127005267681934993146106559814957214343329526738855391636783709159888039713027439125612537192960660415428270862,49197885596603704851722121560138296196898985488972472169583258575538549001033408854682164737690726172900590225372263185971349795666942730801206906274288252528983016447515443,8025778064220671035633683398656850853044245859353588967210131974750440071588625593059468758627679768915300297488833341,70580908382810644902549455969092,1633828193715324655520160946041964879745645016029446526401507984140351533980369262087778704225,32453885830527166342785341260569442,529029348126754341461529853155187555,6155181613292898630990287569819989069749413084811210464110,172890644009763407217698568807149773235824956364432714259770828573161449836699289922610355628965884207566243054056490393147474243993411414282186365931,20718694437217847327953931712471406205826003347183868908,23261634368363277532438137859901730624266463937939814565157752397528608952832475061819276217207695471793663269357198041121728285029178354,5457650758037949251451882445735270074669705574455937890080104666811505122608403254413353604655423007456675319851468463099,11727264924923378465071581599649979695868097820340021400668664634367]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 64461095849348430651941284965191726498750438022609544702955924716489738235106915247554097560278029073716358627493562339801378430336667130594254049056233071768096773905935673083931565758394968321714816533022201382239336907300446473692562019560555261828403386318426658876508960686363294344749835213731199542988183077591160130340222794010010629631156509089896482195339476423664801804577869280953258078584026969847963866122658555266495071268831744735428053851709258197719241781569856327690266642196773372617386270848887330033015770486296257671431609537525492483244643540006469202090972191065281810234712851631370463920947560512428719433466434993111674024860047800335132189423542412217325438876952961800929083185919116754886508441452623120523648319175407967846797205513951602985124858714610590960277043219837858926374950012331966690751177118165089852796237244863954442379924257890113771779955829929609837125535154054368518715938623575868119699779162995559648593294452689014194027436633241486131684799099334407097908601081236320256830228058630829652321071847979842249288874111507778883330558296052761794355721162566442907998264253675638656342344336846220080405014694911702216525676709206135294385307295666818538235271925583193613844322533372171710315854773918778178087371040834394304176383699870715647937482232086022561422726423848086222978801558163065285003529609799122138661399529990571089720069363874367567830601672306192259795200110371019802347072954991891744501747302736142371019321074819558600309216319933841550879354085962441863581191516319427447864112704082652914059439800043420453913918446531505297140760778096879074267032984451624634270334719719782054567140337268534815521478961178975111634028919420076430624624048083739911421291470687202678316436988569311433912925196681758599775775805017305057937444976829928430403312942857712730828484320169497676147968603832353154810863390506211495064745735723844267406697944489736132994197312805702057564493242492312943337518877179224764864245435945105969906833159058614370206254329819283139427063727115339244582646094176352893548572543777676023712574431255846545554189463962831621712949669330759473693241760074295433175458341513486610284457922955270693006678235988443610227024146184961246594687334013009526298549707342142071673842064185991261647159238501562520754845968742996026781104276881934248178148789787594314974027346848026876132540679261078129428267424587316832829531967200193471275038756864402395083767614292807009426364498685799758840929332522812389381109100624684533166631326188679881658063259973868904047339318284718599968235619588474788496122754221187909840287204160992864821051814202194336133954209335378576290945141318164820233459964401918681840143696693728186681975547377776661144784803172720534323842684676217027891777581914399447479737339983283173038184142185240802174221989864676235569061068777588014070177507518267464233866261071600128763792822126649)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [568949567130793450269223302164749506,362231911494812392124038972763471191237,86177979590,578199039156478248738738522048011463,578199039156478248756772711766793424,346273872986520110167428100701165329619,8615833542823565050775149781,302790409756201349773060059964313515115591867607,4686210230531451632411077845423981412209818381626459106073375444271974480737025620865191661197001545627242356232905133005929028829,2529435344557651205417638598729455035971168517594336,305741019896759596738906630199072660711,20721134342739961807856332660203071829789325905876851953,123125231877737225458,658573107011887293368511523666604914882548658544057588,212686864563100137711684613937781185781,314834761338691853084510382245084911214282153215,38802204917687013895478422843031132371426567,8369199392813455730207989001,8533844848983805534307458315,8451637450077722649916710162,94768241939,196734181413226304626873256484921449748,8369186406864074192477592888,4685670560904379459737530447311963159826924657776719829550389766280191789126078530868805510117744854289792163096477493604565229047,420165820853983199219842217726843845235143563501968529391663784580459051899894462062079]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 308668723572224743909257833680886228501667336820539943602504101580014373533640224569432002574407885876591273087718775590863719645335359868411490099435384506212140603024472823094454088812747260892138448629502030202949124190704609323693434709460784118644390661526754759077822015251637392594550523013093829380881066068273945207328308827756879221858581654961685865555347283989670243407638972211539292306331623645013107391980006983069353075264553704698038591508456204745705319600238478294737186191081953648944702118068033566453748651081353891484779743900666273482685084580682121369205929820104551567077886554738541398338756822199446939728904387526393733063400570628358685768493571452872816092589195090199599119935431652650537760485054781997345820964816410486422088110343760550074194269347441997116557594594376464411053973133794200006161047988812807863568083642283020622952592226635651700193107215147973675449311179646373721269929159853863012914616497184649314642507827695051859750662165097411733992711351792852923247511967085892781253874931630554102889633626568482528789694018151287991566124519778404730864846127108395961242784761963503277245323215709641660158346647567872945664285755691136612222561035218951813129122691132279216687595333828850603195078315175304041836016047553566758517825328712744068721058100680398103665140327218573683970902495810107920401456841068874596119910370835933846943599144613706043066582586733970281923552495482187830441271163040962528294228104884672061268848021557473727858410820879202699799758380302089919787860601831648603974578107816423351609454216884876629643684608121812955753492758108409173820819844123122377258781129320913110615271846697021837444052319461135895746283547228330650415515368098943813045631360358760067692929944622160925675607740049895214004006168483005577954418772649492759764011557749517647842662345349273359238478497788883788300794998320774019869767227442786178472971363947054565397710362362168584818982099718494088513149198004618839449773655840237499787331130468254118478779664908128929555873463700176005595862903985155938938705684330037304150018801712475229580556707562458392300220890080285299196265413336955570872443375259270923375335786623781862255602044168132237641867808521527523635692038586793907484368331699985241420238927658869935096888751426532814399927406510002479101201967996427837727812857287201495352030897272327997313810533298430362011821827047369094019030685356215436299740935874454290670023794747936889591573697827200921764316950237199139189219816165066168349466323412787281842807627469075938908194031675115588207124180191123212553076426371886872625927051930681120921812312675327925709659694608673874227172176701139219630671744535675779668112422612854588562258991744297627717035409904616919591742791291357393439670530605200)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [571981269641647883268741509681636127905078754654047498139366188511954809775762019027485300638188302076550877201785496751152690,69907498015659915682935819312695,69235817621356081910089396624955,70580937397031036222988394536511,70580937397474190655024633323073,70580937397621764607614309736099,5496745160676468170803675405988,271177359656683338692977124710313369253,4732928873749772674082656818009754431714854750068657723860253404042958412514364268009240147397057932817280812867056732939279769307,302790409756199321462746027604720534849541218017,171016477228976841759180617838366397257465014099684,302790409756199321462746027604720534849541218024,50956115426719414766926802960424870823369547724704499546839402837329014948444085995,2463369306545899857330242542199544106758859063926508,960866083157786908860118726081225886270143510274711279,10883923475451589069374471280060589854799273715,38802234160702921163622904360303588893794036,306806014093868873568729236397474122205207633658,169727526873315184383614642499293652343704188973460224057094,37484091780545179706202213289533191,567164715075998335477670298763927306,235587887043222293724234884737218616961903220548708493007035154601896307821831024518909296092749682,233962301564917945138728864939003322227,239949940495358226953014583514932716640030223733384560455148647335281357371756698720104320024546621507168038206459505048682352698570391401143613836180680971281332860245461480624337411219373,1662381011047874141364026222526640427441924506069466821603364767900862968071669665781630377906,29856974723800339592255804840255412,244588336937363919459022250847084257207,20718694437217847327953931712471406205826003347183869880,172890641596426254164509097978509739502655463279834703237337027699154785736225887969165957165311341249179497627737567103055563513356762757620561977299,1091050720454362206916163810529004113234406176988524367584302333517715967848371286409494516503049592151733936714982320661537010589088271594245468548155824725168351128896053801855466774461539441564266373106,6378533662745383681616767942774219455565902194669958305861366617937101704830885523945968417270655475943431396087226028223588356282550025236126301548858833125950275821567]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 566891742023844886172204478033694112498137187122131871850703400938089280347334211772214821600151274433794369654290521009735393366579421198610974204085366640600980540110001869649643898564026613636443389852387658668776147771366468274900312680781039758384256808598937113252320743827263656603971947756987865943187681218941074381431872249838712545379896271523607184828751269211545464394127719930214557606905067858617510786027915948565617711466952798720993440346314454315750732341423396744584326409679570895212368010318978728009804588091865670914289128089376083281234562308868160737108921366705156461811167524438111183766795468984568656190467754041765224486018108808023841013530727800128000774032295101262048524259780213454890269637619525794964218931919103644211910273170172583954956121527938884843299506247504294833258872606453928535115421099650592575283682594157061417815386804759157412643903901273069165121112192319375237801729870327443601725818063547866694488999178831323038647010131478743891916190621482786822453640340871364486759294691695707307957480707052576703212791882188422822181963391962264986933760368311810462256898454599866501406019728457860174983698894205778257519379398150704398071354463101386195929099055753379955312198327970941022720969325340069445254479731149808010325397419297171259688168016232729062380393336575855930245602755431203398470504925933848398879482962189271391568956506453892396364116331180076613736057803727839719858660313743364631971796651164415216824929572765239662062546420489157764449119111126083540068487501418672894189393540236639086155943377451301784556355866853986081325847836946748383335936583060875630443065566887403244185112683851089344584055096277235427240027043783374893259658409958369431393366378907399395509000162589306825675167620392334782469735225550854372199420396907815384018084703984143644637197257307702508205402575022200517825570725052727658428586631980580197099030008722323318283221943726428030385794262356554739568779526202942304078734111807461497272420686733266938681944206944651282969910649660477166083581287504154400207972745343818080973941263555308046139307582825295309830133925682666045939972701254416551325553452651806650451432268648638932802688116056433468571413666753697683226752273775960448524894900796316547271857405169925865836119748099774431343343836439411419983697120464507186442656936496430747288509241766317195094669483849453185621128400243377844637677776278149266851083143970876129533353546316895019854069767767422767101481914009402383112291647000909708166199129501325864400825042708084210854672262276391811280936532602461699664483981140450010891228124296384415085333644593393909253105039684413961503029453531742280125349014959006054439167488610415865479032001612214161279594186247645747170437126429122883761205733238849548617337930604090364278701665485623287826985903907744027063696503082415764292256)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [362233209569035489492563294073741779100,528804429267223776993679060678844743,308768962809821606156657475602095009107030417739,8578357880237797275053533830126858539825263918788648338537182945183205097639916951175672860778945,323754181846391095693017179995527235970925006601503173074887398255477319597536956061641261720066181746178734204377857662188018501427503572,6378553886312873239488039853508234709617932593460530202023692637755008448306166980486197366397734549944094776811172281828868480404754410148973588391138494468059138466303]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 368223074761654314991814254823644684322050630496769676632735726113763304705710432452268878881204030165409459765348342696455213528930123003293289865553170424616379874712711080480379689692996654035215151628483737210861740219435081917326184773986081134315706245927623415615848390943463893266356193910903729002952646282555772647599957941173441067142469030382581247409114070502799769191822275386050091917824501085306463032622841092631912257459462232592286268328500294968402674884267652523091598088393995053893322941493047636738493539962485026332641238133200618036938761609850267074664905584994480638761867067916410410696862154514052399054807489443035944875758376385290922434435218179157165000967549722519768652105270595429842431873918317434661422781443138655439540279825411982544844043497876050077347818551831822805310040122821360211312824414440206544889913308342033472539871532721808471935273253238837070853003098649055465247187537780923695043217992043214767269132252541793842163845009828660033336524060686506838144632027417291031631347386014311692497926437654317151121939240547200193645303100866968441196103361936486888265091803162575725498766139149364913040779631069146637779222170907376003578521767131812377021239248091124843214632745654682793328498298973028724565885563833670095196594030990954848757227163258908796234812948309990288437659787410774740240144149527238008311921049862728245745802802578014042874886573900016919267656355218422568027990585345664126150536890337748062704616900380168110931621990920941209177918808177737857725574921614630900464452520425414252157381360015787032802295285333704832582742831984994060305252425016218381753057984673258439704576285746281277233258920491374440612194231216594488235212176934181227968312999697554937983233651554439436792143588875483727906272087852324873518284659469968230512810419219468817366901291344579500577243215112833771798348959271931189485821651285472015790147538078084070008324691113281288964430830446381435773782677725720109867295927993760297805015546665401232133188675912886567514288313854745251967358499056768737921477937551289958926501421758251737683001243457135204613181061317899568925162878874140279642707669006660397344058705744011210925757053248418366026177200674582527552289172856078032822608005765949961946839576329867433519411106203272179027890530433208375010375657570078830371313180387109847883165377234132123010958877133415566394029816224826761766783730788300839788746410932387446127748684067780333479991795611465611285758333859731815425900906058918184737823480516703286881507211845648438837643903368787830478205939622013256749649914281234881322015381814897459460274811960439007856557256722165705392316161480919954626081003718282126705438695844776102710101928439229569985930796863265570949956)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [80390663881311664796666471794736194827880965710487,13364845814587690340936718302864637510997961252926511751928,2814918764644101077698955275057457929855766,578199712603116866558250497722917657,2814898161285816289026058168223756855517996,69821932329302720125578797568559097644662933917730407487715599183318493447194570723059546130128839452115767180080292406232,8615837084598515163938792409,310820877789682152272845858932537176506554000346,2510084923373220425679951425082609582056411,70971840478138296606909948640936724649661804666864170332745697380568419988818688468562880835793579998593272575302542926816,4599141441807194467726730384687411340280,8113157971810605903526664248559214679688897561112420335404300933020841612064517009228895618604553438172365577447908349,8478009505827426559996306431]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 18970393453432137613248312634247180984679635210377572722610343712319454206226199300247527894082121335208067804055626260009186060028253936317474657131583121201584484965649775372818241239533897889774098188282543498936693149002835908318496800884212786715186869720423679256738714958329977384763824123348177271533693346346251432686753936384532206057488762669435912784053846233831621415181158531807556891506799972994995970949984188760389170740401051201082846536416133961193171473563930787205013937527873368739015272195851167865134564024705202265265293894910636207267170307251905618876463678596157110050465253735292372958526423549603425610629759865036471145750696805545483174955789122426034376745830838676351573332539496784295861325302988852798521256602246122401652264517433489408411339196117897182026390922500383975506768395770588925409052955295395135995179787575932151223213714153482948364312960253065400866196629379378182366830237311285743579359278419767499179820849539838265990821035536687246436698997496464852966296566286152783168349980415588547923711034664853801017577893876115802445759649867820987903717393490364628047563696145733234932769848360870707458220756915719291541040276284666506444413409016425948063339644134861560395699112514527259407475363947786582674834563134380650027258015954461095347756847191130591771814634174413738285780354545992010865992998961894714394090414936315085992136978535031694485404598028627336846444824630581740597153617572602364019503013868460421684019123897869353900909277771848267730260540613802616889875137315744939060076812661238938039240467857009343673118943641451472324972517143381083918532066252695767939975648551333169907300059225493688283241613797141992842501647857141547459144327179125091256942781785711098148416762699019765613752540333242440041722073041167380523092940836936436825173055090094071217021612016957746629989477029995102229481543758967044122315056104038506573381171157852604376790102437110171850735098116946503998881362665272011664918562322183563141188995644196142930962410743165613067936994198943131077136558326824102035304209852797823538762916278339948425453870754018523119136043668924404387074014387121715681770141100428451454662108685649707653322685336707587586387715405645218774045107112297017015194452388170662838105377404914889008371827571262124149005854355869122374334765227630885861718107655317723083079144315531689323389832791545900005443142009472830704994334730957091806930075720276759089258932152376693062857267593790382341245625808263724662937050508897887795509060362789687300160356860022090772499741108677930329166168321051060033099153629574268454653268454529012269026548452665110900497974272962004497520646250617622079636488845382300347449015179978472997251246228389655090023096830593185680063222512050381280781535008330934944774411636687591351546928244800073093701328204674203368300186462063313688077885858120785954016367952596072649)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2480176932252463298390207553230790958544143329109013,25077361310347224867969864266652093644995679014496881513126627982367234957760917843293901480691438861798659579102344570171821424403129388,71879662700903225407960857724844029533023370737622373271968226256895491679106218699453118230729205436124063484014648992813,581401317196910879846321695591681560405791739017466731389305700278482047597144869756993646709454868597076513197658746638148654,38633434255168223333204980005715659679372098534577235974208529467378763125627357962181661962381886567606082708537,8523185098791835952829443009601334160848008597895701389792637861258773654249159857153925326819449591559509549972038714,8577362857311878361746326689739031629829993239392591378961066764689611521684968521744619942919916350565618663458710587,3307912407904249249048401257539,32453885830527166577005508574848068,9813313462074177831624325170201833363219522629,126764632968600560711,3347538578714815561094660203593,4536115777825355249546074104907,26773998929513734887185240662582349,2858492186519260925880787717427088135922769,2923821084786264716932543426334345320834133,1017796328190263517451947214265233930009062609401259095,528804409451706941114944800006710360,24621389435347596529836554104179475899935204442,4823762508580990610192659829034271611326139656248521946092410007988024791767651507397199732245770643671376040703539514213306311775,583287600305674964721934190460553186609280985878781936563410424618715866836439003255637447334423213541556745364600291929990245,365738503444541428412297988868476615265093827057151884318967742411026568743877972759565516237806900298762348853830795,71879662700903372198596710837453284908455849501094498887661257594495900990961135155823490030409262490236534427096874853520,71879662700903225407960857724844029533023370737622373325894703216364100351599144292184701321186027746870736548468099228821,12848960475441717924639210811975569468245895325683843966109,4762839590477086539975267318148224249449775384607906386477823194851378650755352099552051793685860994889249522728432881630242251934,71887843543342032521951158961817123960513833267601213335125098729249395653383752055948833885785926348601006181285504328870,70581019604872646355987730375847,588904074485822681120329241407133862530069168803726319179969121300199817250049510860966030759413477499064955041426552381351225,212686864880023667805880516603068523949,4823762508560787231064189718379907432526605417904832282620012971185480527565481313631662327916633001894636068332241324117776770503,4823762508560787231064189718379907399143650387804551040833350978877948513226680840558564636044676470714368035641263763410955380170,2651898025478063096043661583372125528750767150590959884463709305318840075507578427307439872129385338486678834946179457945992566952234783450587,32453885830527019003052918898435548,4762842813185476808074321666942796957061589438514383102504213725479847351772998172025461185155814742508022995300210649033951258079,1091050309325982516386250949290485161157884052764844298815711833742250515682353072218114146526290399873274467655817311263113202055200045802942154818917078553820609975026937335962194939860678821414365668863]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 700805456999247989804203430872383727941700961394305862141383199650951039203646221319237604850955609340315180218947376752412844888879276368311947916159566476879487173959701699940548687663300502680747436850039231144089259973193210921964212750112905498984359460089716158952539530691260894765101707224836500684789709093208811091033035570552786617255144301548140959906187861214583546239352983995585974079923639048271988933376592183192894759954902609254417739568688024368664027390228798833560367085806349270870187406593329695025917540287207331695175520420468443630722566420785582256482439422007180406072492822135119406692998243130672436264811496954250536985347665031803902487865661072122147960246840989706399894684194690134225094746351454171001064102932426808088539867148240064018364895335466020553564263176566792075810447721371120987395902418392280396110946682107980256397697278609933648659625297560966852118292126863103396741588063554322837548485018191958395294724194293407252373752128726152974392888377874680072329398592718624161617164709074880256398910624561021905236611106847455975364453797474426062671852041245960684116078872290229164636157194724635600407129238489767745165224821605494219731095926009528849563849885709641857876544510043805930750141511559305735700957854635692269206858149507260783231489072839419576127950998263425007237965839811025215871465738455810073758934653713407358297721359228761780300397520704862764834336597442181015097118358486273439594707133418528744494902211347845746004272421514169912937013618506704295361102041558288135569563749823642576271244414525944636852990004052253124073168518325233907816605702111880581936820356306260092318961738054162553504577100958655339204729291670042052207402240637426162367598997799032787784182471357181406720767567483967075065480402265388679361086131245137880992536503149117240346172954521793806528235627657373829121531179915461246024271277557391015253797293590499171252151037866748754941328770247447901516983012087497011369973302145722653499291339634492964431846418029933463572994502346747593018737915109124072766010680145739533671968752033096078269128326635130732183555679753486862386383951591506459181720207619029163663473026018024649661549914888837159520700337267586571128980918911269685317132176730410750791183134916167924327061299047956257217222569940741063074313381364155322448847633941887226378014884821877026374457216829699880734586849621159906988684776044239966111781391303775048596786797018312601720817516185910278641962299543030350373167145242022836095125693182812287464785627202044005374036455752305235904500141205804794151659590988239784205030736855791804362722222424509301908465123864577616412796773690774781194017401047996642762821356840757027000607189042646383954971202774348658535963692881004122859227366697220777564242752012546145944772950862550464732559430282868476586944379219531529903497924048027338514856693065673638771523872919673275382661634887521)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [38633434255168223333147939018699636697496953144457432072644252870963552169486772376857559656277007525832818796541]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 510 s11 9728 (Replay.Compact.unpack 510 9728 1446097500611342538646160393205453426044897392866215417134587938465532039319958105020063997295765969807497276996265321661423208635256075967237655657596201977207498933467014799250600026744639507658198301827015400511952600939954182766776823858183956146494186632507361737154637083466164329469365387459520359076061224881861239151441780750243842942256791111512434186403024544503827459096116927509621185599175434191794480268033639956593081672389742180830942239500059468571178960082583714615289539369768086787723670030841749923972388209970185536553876730602409508636827637342163886824034343632289748890580675082925012391842766885452005733313812532943315977064689093535256112141648267204448302196312458118517026098927978264148942833592072833556969249606291496630108791489411735507437768963066305069430259081672351557996141478781712006673557065381000352215143137768441544577500396991593797896351915879165722421565807559836995211785502113987446640037651885670900269507761000737687609131325766534806456489360612149403254926234929261977212441495508800273273687383664640623164609326331375295306455330015956499371490040902632138568809219910868754790864252560775419808115715482501237714786977399285022683048201798627292314817554450093565686024395237026464464551157166587825318076510912975310618126900627323794401891377845330315738748729911479908716719944594846489267682332879081871842947294268978745201912784275284064637874632038493196140737465306790778652249409854387370585530756501197191614916901327956408708048630450239633774283481420424888200150664720401043396564275192341652171338916805123685405706228859717828834981579463540823133393179121787076927896550610076390272864431198571909584881700254835196700205257232049189304534343157310644168965978307558243524922390499777296754508838299266901211552263564911241814637126256750452306708016323100942378896395504804514214388633953579037395174830051117898591998305663257995837873284180779463685102843125020025088640389404789983775063732278560230682876667070613896190398023703554847628696268093888070127456006212456392185689434644056216654627759890842097882024184493578666048777215213601025240932198770201123089238339721571970239945248815278397854835574906915853907366249381516987517389812026807553738037929466727765760843429617043171212542752256584046385707137381760032280343352167736756807647464785303701360216491044882829130859581750855180558712294420370499660909560774895645668042287730239111993198384189211231469140269210116253003910002069627857829448377059991902862992480661812489219086998528692593692239610188377140623150906447746980721689256548328223386159747278813617550423216052586595154514241748146398632819788821594285911161701809488837884706021005292445969870437739978412655874523205459881587737317603762773817921238404818635683905769530886635594706249256750648705814669891796111633)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 235202681505938093380504814702349500656173123482932513487575700138743503520360 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))) 10237
  rw [show get s12 10237 = 235202681505938093380504814702349500656173123482932513487575700138743503520360 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 235202681505938093380504814702349500656173123482932513487575700138743503520360)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = true)
    (b20 : f 20 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 235202681505938093380504814702349500656173123482932513487575700138743503520360 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (235202681505938093380504814702349500656173123482932513487575700138743503520360 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=41 ∨ z.val=45 ∨ z.val=48 ∨ z.val=53 ∨ z.val=56 ∨ z.val=58 ∨ z.val=65 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=257 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b20,b22,b24,b26,b28,b29,b32,b49,b51,b61,b64,b65,b76,b77,b86,b90,b102,b112,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have b20 : plus l z d 20 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 19 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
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
