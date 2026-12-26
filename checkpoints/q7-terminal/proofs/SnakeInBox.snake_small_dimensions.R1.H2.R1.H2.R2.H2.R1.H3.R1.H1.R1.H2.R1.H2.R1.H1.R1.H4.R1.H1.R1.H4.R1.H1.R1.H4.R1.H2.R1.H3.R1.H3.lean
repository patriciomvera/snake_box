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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 46734412128261)) (.fork (leaf 4440547) (leaf 4489617)))) (.fork (.fork (leaf 101716973625397) (.fork (leaf 39729766433) (leaf 138003676356763))) (.fork (.fork (leaf 83022725570691) (leaf 466329117457)) (.fork (leaf 1163737994057486516208356474966) (leaf 85214231748627))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel)),⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16084282273381965851) (.fork (leaf 128108474212521) (leaf 119307817394327))) (.fork (.fork (leaf 56007327) (leaf 871577492225609516479488327712)) (.fork (leaf 44562194537) (leaf 68723570810925)))) (.fork (.fork (.fork (leaf 57842559) (leaf 130303738880045)) (.fork (leaf 141304224768221) (leaf 52615184480))) (.fork (.fork (leaf 131407143526599) (leaf 55597677)) (.fork (leaf 42548682827) (leaf 130306960629837))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel)),(monoC true 16 5 (by decide))⟩,⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 470490374939) (leaf 97318524526761))) (.fork (.fork (leaf 136903762043033) (leaf 107211444477955)) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)))) (.fork (.fork (leaf 86322065858587) (.fork (leaf 140200551768223) (leaf 4456847))) (.fork (.fork (leaf 54516201) (leaf 132505178595529)) (.fork (leaf 72018749857795) (leaf 95119232770093))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),⟨(incC true 26 52 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138005018271867) (.fork (leaf 130303738617901) (leaf 125908377247941))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 52232641437727) (leaf 41206341687)))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 4538759)) (.fork (leaf 434381398715) (leaf 57236277))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 141304358904001)) (.fork (leaf 4522455) (leaf 87421576536091))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 2 4 2 (by decide +kernel)),(monoC true 25 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 59930162339885) (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 56318661) (leaf 103915996946589)) (.fork (leaf 113811198713999) (leaf 124806583574659)))) (.fork (.fork (leaf 475457037097) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (.fork (leaf 43433863667727) (leaf 4407735)) (.fork (leaf 53332555800657) (leaf 43219853397))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 29 59 11 (by decide +kernel)),⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 440421933773) (.fork (leaf 4489677) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 138005018599635) (leaf 472101184289)) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065)))) (.fork (.fork (.fork (leaf 4473219) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 46732801187861) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307))))) :=
  ⟨⟨⟨(incC true 6 13 3 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(incC true 27 55 8 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95119231787051) (.fork (leaf 58384713) (leaf 53332555800661))) (.fork (.fork (leaf 139105066770555) (leaf 4407763)) (.fork (leaf 4391291) (leaf 124807926014083)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 452503003883)) (.fork (leaf 99516876496949) (leaf 69825498701911))) (.fork (.fork (leaf 109412615250051) (leaf 4489629)) (.fork (leaf 467537224469) (leaf 1163737994057491022557568614486))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),⟨(endC h 35 true (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 119307817394325) (.fork (leaf 460020114175) (leaf 673))) (.fork (.fork (leaf 54139323) (leaf 1143928535577249675705230409806)) (.fork (leaf 4522401) (leaf 89618989211651)))) (.fork (.fork (.fork (leaf 4506029) (leaf 4538837)) (.fork (leaf 113812943986823) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 455724622579) (leaf 42817151055)) (.fork (leaf 88520954880137) (leaf 53598585))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 108] (by decide)) (by decide +kernel)),⟨(incC true 19 38 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 8 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)) (by decide +kernel)),(monoC true 5 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 470893077275) (leaf 132503030833321))) (.fork (.fork (leaf 4424193) (leaf 136903762026649)) (.fork (leaf 107213323526147) (leaf 102815008776219)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4563499) (leaf 54696447))) (.fork (.fork (leaf 132505178579145) (leaf 4489723)) (.fork (leaf 1158785629363652716748094996564) (leaf 119311307448517))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel)),⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 51809779796) (.fork (leaf 56630687899719) (leaf 4588005))) (.fork (.fork (leaf 55450203) (leaf 42334217805837)) (.fork (leaf 42145980485) (leaf 110511187370119)))) (.fork (.fork (.fork (leaf 435992208065) (leaf 114912723574861)) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 141304224686273) (leaf 62125695672337)) (.fork (leaf 119311441764505) (leaf 4456857))))) :=
  ⟨⟨⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 3 7 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56367819) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (.fork (leaf 4587983) (leaf 100616656707719)) (.fork (leaf 476933612333) (leaf 1124119076801887445821395845190)))) (.fork (.fork (.fork (leaf 15976165094388424707) (leaf 43756789853)) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (.fork (leaf 139104664330421) (leaf 4571523)) (.fork (leaf 4440523) (leaf 140203773452463))))) :=
  ⟨⟨⟨(monoC true 20 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 11 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)) (.fork (leaf 4342099) (leaf 1049843277505555235159850156072)))) (.fork (.fork (.fork (leaf 58384741) (leaf 4571561)) (.fork (leaf 139105067229307) (leaf 95111044505613))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 49796268086)) (.fork (leaf 4538769) (leaf 55220799))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4227337) (.fork (leaf 134702591025205) (leaf 40132468775))) (.fork (.fork (leaf 138003407790235) (leaf 4407791)) (.fork (leaf 1020129090227928585098253926428) (leaf 57056031)))) (.fork (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 136905372803241) (leaf 136901614280873))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 44964896879)) (.fork (leaf 35738356211743) (leaf 44535523156041))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),(carry (bothC h 18 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(monoC true 24 6 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4588021) (.fork (leaf 4424097) (leaf 4440533))) (.fork (.fork (leaf 135805190037703) (leaf 55614063)) (.fork (leaf 42682916941) (leaf 53565813)))) (.fork (.fork (.fork (leaf 4424177) (leaf 88521357598865)) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 107211712913411)) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide)) (by decide +kernel)),(monoC true 16 6 (by decide))⟩,⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69826438291535) (.fork (leaf 16480603444543774819) (leaf 130307497500845))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 1104319288916514748262704726078) (leaf 54663675)))) (.fork (.fork (.fork (leaf 4276601) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837))) (.fork (.fork (leaf 51407077454) (leaf 4473317)) (.fork (leaf 623) (leaf 92918464454791))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53205321) (.fork (leaf 53330676293661) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413)) (.fork (leaf 42686259806) (leaf 444985893593)))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 141304358985951) (leaf 457201197817))) (.fork (.fork (leaf 647) (leaf 55528894341157)) (.fork (leaf 4587981) (leaf 136905641205941))))) :=
  ⟨⟨⟨(monoC true 3 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel)),(incC true 17 35 7 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106113677861009) (.fork (leaf 57662313) (leaf 575))) (.fork (.fork (leaf 4530727) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219)))) (.fork (.fork (leaf 99515801968661) (.fork (leaf 48051224604) (leaf 127008828317795))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),⟨(monoC true 27 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel)),⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 4522451) (leaf 117111747322053))) (.fork (.fork (leaf 61029808365639) (leaf 50601672770)) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)))) (.fork (.fork (.fork (leaf 53332689936415) (leaf 4972718)) (.fork (leaf 53008689) (leaf 53330676293663))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4571549)) (.fork (leaf 57105189) (leaf 35737416622125))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩,⟨(monoC true 2 1 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407767) (.fork (leaf 15940171481205268579) (leaf 57729796874249))) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 45636067449)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 124805644050563) (leaf 58022805)) (.fork (leaf 4235779) (leaf 53332690018391))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),(monoC true 19 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel)),⟨(incC true 8 16 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 10 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 53823291506) (leaf 641))) (.fork (.fork (leaf 69827109511271) (leaf 4588017)) (.fork (leaf 88521223381137) (leaf 57613155)))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 4522497)) (.fork (leaf 4432411) (leaf 4456905))) (.fork (.fork (leaf 120406926319643) (leaf 464449839883)) (.fork (leaf 4522431) (leaf 129207986053219))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),(monoC true 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 448207512287) (.fork (leaf 137997098901619) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 52212482138) (leaf 631)) (.fork (leaf 110511187435657) (leaf 437334549187)))) (.fork (.fork (leaf 121509793800269) (.fork (leaf 68727597867061) (leaf 76425118900227))) (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 4260169) (leaf 138004481728715))))) :=
  ⟨⟨⟨(incC true 11 22 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538777) (.fork (leaf 124801482776611) (leaf 58399683))) (.fork (.fork (leaf 11545476112387) (leaf 53332287348809)) (.fork (leaf 140204578824383) (leaf 132506789388457)))) (.fork (.fork (.fork (leaf 655) (leaf 112711552868493)) (.fork (leaf 53959077) (leaf 1030033819615609698666218127392))) (.fork (.fork (leaf 473577759523) (leaf 99517816021045)) (.fork (leaf 583) (leaf 1223161534422098876556561989742))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 88521223397517) (.fork (leaf 56908557) (leaf 48856629288))) (.fork (.fork (leaf 46734143692805) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818)))) (.fork (.fork (.fork (leaf 4497955) (leaf 4424105)) (.fork (leaf 58384761) (leaf 4555177))) (.fork (.fork (leaf 140204713140347) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),⟨(monoC true 23 8 (by decide)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 91818818592899) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 121506572230797) (leaf 4432411)) (.fork (leaf 85214231748619) (leaf 16079778123998781467)))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 101716973658265)) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (.fork (leaf 4555253) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel)),(incC true 28 56 10 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66527500755017) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (.fork (leaf 635) (leaf 437603017411)) (.fork (leaf 68727329169461) (leaf 57449295)))) (.fork (.fork (leaf 80823433846787) (.fork (leaf 1129071441495703231432567619656) (leaf 132507057627309))) (.fork (.fork (leaf 86322065793051) (leaf 56531679)) (.fork (leaf 54532587) (leaf 1044890913106887354177939357734))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 4 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel)),(monoC true 21 7 (by decide))⟩,⟨(monoC true 10 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72019286728707) (.fork (leaf 103915460059181) (leaf 138004481663099))) (.fork (.fork (leaf 134705007239381) (leaf 940910596906454227163330347068)) (.fork (leaf 55401045) (leaf 4522421)))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 615)) (.fork (leaf 139103053652125) (leaf 114912724033613))) (.fork (.fork (leaf 122606352326811) (leaf 1064700371365736244199323451438)) (.fork (leaf 68726792233005) (leaf 16516627844052246619))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 53331750395977) (leaf 99517413531813)))) (.fork (.fork (.fork (leaf 58186665) (leaf 141304358985975)) (.fork (leaf 54494462076) (leaf 4407703))) (.fork (.fork (leaf 457066963705) (leaf 645)) (.fork (leaf 53778831) (leaf 4506061))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 61 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603))) (.fork (.fork (leaf 57645927) (leaf 4407731)) (.fork (leaf 68725718556749) (leaf 569)))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 4587977)) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 46732801122309)) (.fork (leaf 54876693) (leaf 137997233119347))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48934106603603) (.fork (leaf 4489643) (leaf 140204578857083))) (.fork (.fork (leaf 124808194449539) (leaf 98416693764227)) (.fork (leaf 55253571) (leaf 53332690001951)))) (.fork (.fork (leaf 40669405231) (.fork (leaf 965653078595662189055595044870) (leaf 52822711))) (.fork (.fork (leaf 35736342749201) (leaf 121509793849421)) (.fork (leaf 4522397) (leaf 57088803))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel)),(incC true 1 2 1 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 16408510665058967587) (leaf 56171187))) (.fork (.fork (leaf 138001394393243) (leaf 45501833335)) (.fork (leaf 69823350956063) (leaf 443509318355)))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361)) (.fork (leaf 58006419) (leaf 107211175518211))) (.fork (.fork (leaf 4555181) (leaf 4587989)) (.fork (leaf 69827243532351) (leaf 639))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel)),(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 33, 65, 97] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4530727) (leaf 53332555767885))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 136904835801289)) (.fork (leaf 16480616639220310139) (leaf 120407194820635)))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 4407743)) (.fork (leaf 46843117578) (leaf 448073278175))) (.fork (.fork (leaf 114912724066449) (leaf 4391289)) (.fork (leaf 4407719) (leaf 1158785629363639204299945443412))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4358525) (.fork (leaf 51944013910) (leaf 87421443301511))) (.fork (.fork (leaf 629) (leaf 110512261111943)) (.fork (leaf 67627683438675) (leaf 4456879)))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 4473241)) (.fork (leaf 461765157637) (leaf 124802288115811))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 445254361817)) (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩,⟨(incC true 20 41 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407799) (.fork (leaf 58383297) (leaf 66526426882133))) (.fork (.fork (leaf 85214231765019) (leaf 15971660945005240323)) (.fork (leaf 136905372803301) (leaf 55958169)))) (.fork (.fork (leaf 653) (.fork (leaf 111610833232003) (leaf 53942691))) (.fork (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670)) (.fork (leaf 99513654485013) (leaf 4596271))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),(monoC true 7 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52231030431771) (.fork (leaf 4571547) (leaf 56892171))) (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 55056939) (leaf 95111044505643)))) (.fork (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)) (.fork (leaf 95115071070253) (leaf 1153833264669796396540917596242))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 4571537) (leaf 452368769771))) (.fork (.fork (leaf 103915996749877) (leaf 599)) (.fork (leaf 91819355463811) (leaf 112707257376845)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 85218258313243) (leaf 132506789159081))) (.fork (.fork (leaf 119309428007063) (leaf 56138415)) (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(incC true 14 28 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 671) (.fork (leaf 69823350956087) (leaf 54122937))) (.fork (.fork (leaf 53331750412365) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 4473301)))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 455590388467)) (.fork (leaf 1084509830362490931463398277174) (leaf 5218380))) (.fork (.fork (leaf 53582199) (leaf 1138976170883411369896696709196)) (.fork (leaf 470758843163) (leaf 89620063739907))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)) (by decide +kernel)),(monoC true 8 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)) (by decide +kernel)),(incC true 16 32 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (dblC h 37 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 69826438291503) (leaf 16476099295160590435))) (.fork (.fork (leaf 44535523156043) (leaf 139104127393965)) (.fork (leaf 87421577486363) (leaf 463241732871)))) (.fork (.fork (leaf 125909315919971) (.fork (leaf 54680061) (leaf 4301323))) (.fork (.fork (leaf 58384669) (leaf 4407803)) (.fork (leaf 4268551) (leaf 56630151028807))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 13 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 110510650499207)) (.fork (leaf 435857973953) (leaf 121510062301261)))) (.fork (.fork (.fork (leaf 57269049) (leaf 35737416605713)) (.fork (leaf 119311441764553) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 4506089) (leaf 56351433)) (.fork (leaf 124801348558915) (leaf 5218911))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 15 6 (by decide)),(carry (bothC h 31 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩,⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54335955) (.fork (leaf 4506063) (leaf 62128917192781))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 141304358985919) (leaf 4522391)))) (.fork (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 85221614641283) (leaf 440690401997))) (.fork (.fork (leaf 136905641074869) (leaf 472369652513)) (.fork (leaf 38655893521) (leaf 1168690358751333830316596461656))))) :=
  ⟨⟨⟨(monoC true 9 5 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 132507191861423) (leaf 54431396159491))) (.fork (.fork (leaf 127008828055651) (leaf 55024167)) (.fork (leaf 4571563) (leaf 140204578398331)))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 69825498701855))) (.fork (.fork (leaf 139103053717709) (leaf 53002939)) (.fork (leaf 88521357615255) (leaf 467805692693))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 66526963769417) (leaf 26941189365777))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 138001260044443)))) (.fork (.fork (leaf 4342113) (.fork (leaf 681) (leaf 96217938927759))) (.fork (.fork (leaf 62128917192783) (leaf 124805778268291)) (.fork (leaf 475322802985) (leaf 4235779))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(incC true 29 59 10 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 53746059))) (.fork (.fork (leaf 4424141) (leaf 138005152948451)) (.fork (leaf 106113677893785) (leaf 40133315338245)))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 99513654485043)) (.fork (leaf 136903761928345) (leaf 4440451))) (.fork (.fork (leaf 4473289) (leaf 102814740209691)) (.fork (leaf 56711925) (leaf 47245819920))))) :=
  ⟨⟨⟨(monoC true 17 5 (by decide)),⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(monoC true 6 2 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4358465) (.fork (leaf 133606032564323) (leaf 132505178579089))) (.fork (.fork (leaf 137997098901611) (leaf 58384695)) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 100615582834823)) (.fork (leaf 42414448713) (leaf 110512261177481))) (.fork (.fork (leaf 53401953) (leaf 130305886822477)) (.fork (leaf 66528306044981) (leaf 80823165411331))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(endC h 26 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 35 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 4 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129856897103) (.fork (leaf 16512158879041675419) (leaf 138004481728683))) (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 124802288148579) (leaf 133)))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 54483429)) (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 478410187567) (leaf 37933755179011)) (.fork (leaf 66526963769431) (leaf 4407751))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 35738221977645) (leaf 112711552966797)) (.fork (leaf 57826173) (leaf 134702322573365)))) (.fork (.fork (leaf 134702322065461) (.fork (leaf 91818415939715) (leaf 121506840682651))) (.fork (.fork (leaf 466194883345) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 139105066262651))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 1267728283084220669928156954752) (leaf 89619526868995)))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 102814874558491)) (.fork (leaf 463107498759) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4260217) (leaf 72020360470531)) (.fork (leaf 95119232573485) (leaf 138004481400955))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩,⟨(incC true 21 42 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 4555189))) (.fork (.fork (leaf 41743278143) (leaf 84122371432583)) (.fork (leaf 53188935) (leaf 57252663)))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857)) (.fork (leaf 4587991) (leaf 120406925860891))) (.fork (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)) (.fork (leaf 56335047) (leaf 124801751228515))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),⟨(monoC true 15 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(monoC true 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 96218744414351)))) (.fork (.fork (.fork (leaf 141304358985967) (leaf 1124119076801887445271303995462)) (.fork (leaf 54628696190) (leaf 132506789404873))) (.fork (.fork (leaf 55810695) (leaf 43354087511)) (.fork (leaf 440556167885) (leaf 4538829))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 7 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(incC true 6 13 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 51132995575837))) (.fork (.fork (leaf 38521659407) (leaf 4505987)) (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759)))) (.fork (.fork (leaf 4407707) (.fork (leaf 133606166782051) (leaf 114909770817673))) (.fork (.fork (leaf 54893079) (leaf 137997233119339)) (.fork (leaf 4211027) (leaf 1247918824308831417896466317432))))) :=
  ⟨⟨⟨(incC true 27 55 9 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384719) (.fork (leaf 4506027) (leaf 140204578791547))) (.fork (.fork (leaf 124808731320451) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 4374793)))) (.fork (.fork (.fork (leaf 134702322327605) (leaf 69825498701903)) (.fork (leaf 4972590) (leaf 4407687))) (.fork (.fork (leaf 4588015) (leaf 4538781)) (.fork (leaf 467671458581) (leaf 141304358969585))))) :=
  ⟨⟨⟨(endC h 38 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 16404006515675783203) (leaf 460154348287))) (.fork (.fork (leaf 138001528610971) (leaf 4292961)) (.fork (leaf 679) (leaf 96216999387271)))) (.fork (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (.fork (leaf 62127843434569) (leaf 4571565))) (.fork (.fork (leaf 4465183) (leaf 945862961526514563876414799934)) (.fork (leaf 118210990497927) (leaf 66527500738633))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(incC true 19 38 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 8 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 119310501748873)) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249)))) (.fork (.fork (.fork (leaf 4407683) (leaf 4424137)) (.fork (leaf 16476112489837125755) (leaf 102814740275227))) (.fork (.fork (leaf 56695539) (leaf 127008962797667)) (.fork (leaf 54712833) (leaf 137997233135739))))) :=
  ⟨⟨⟨(carry (missingC h 55 (by decide)) (by decide +kernel)),⟨(incC true 16 32 8 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 100615985504407) (leaf 42280214599))) (.fork (.fork (leaf 4440541) (leaf 92919001391241)) (.fork (leaf 53385567) (leaf 53332555735117)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 124801482776643))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 478275953455)) (.fork (leaf 85214097530899) (leaf 119311441666247))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 4 2 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (.fork (leaf 43891023967) (leaf 95118293082253)) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787)))) (.fork (.fork (.fork (leaf 39058595863) (leaf 4473305)) (.fork (leaf 78624276406403) (leaf 88521223397525))) (.fork (.fork (leaf 466060649233) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel)),(monoC true 28 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 23 47 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 451026428647) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 4407723) (leaf 841863304062557166928214507588)) (.fork (leaf 139105067032699) (leaf 4358523)))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003))) (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 109411541508227) (leaf 4440477))))) :=
  ⟨⟨⟨(incC true 13 26 5 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57072417) (.fork (leaf 66526963769429) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 136904835670185) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 57990033)) (.fork (leaf 4489645) (leaf 4522453))) (.fork (.fork (leaf 66528037642341) (leaf 53286355050)) (.fork (leaf 55630449) (leaf 1084509830141125496230477217846))))) :=
  ⟨⟨⟨(monoC true 24 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 6 (by decide))⟩,⟨(carry (bothC h 55 (by decide)) (by decide +kernel)),(incC true 8 16 3 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 107] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 4489713) (leaf 97318390276241))) (.fork (.fork (leaf 67626072694811) (leaf 119311307448473)) (.fork (leaf 107212249784323) (leaf 61029808201775)))) (.fork (.fork (leaf 87421577420827) (.fork (leaf 127008827564131) (leaf 46574649350))) (.fork (.fork (leaf 447939044063) (leaf 141303956299993)) (.fork (leaf 4440571) (leaf 114912724066501))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 11 22 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555237) (.fork (leaf 625) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 92919001325703) (leaf 130306155323469)) (.fork (leaf 67627817787491) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 53332287299657) (leaf 461630923525)) (.fork (leaf 445120127705) (leaf 53331750395921))) (.fork (.fork (leaf 127005338443943) (leaf 58219437)) (.fork (leaf 53332287348821) (leaf 457335431929))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 44, 48] (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,⟨(incC true 9 19 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 649) (.fork (leaf 85221748859011) (leaf 139104664461493))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 4522395) (leaf 56875785)))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 133606435217507)) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 58384737)) (.fork (leaf 97318390292525) (leaf 138005018534011))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318389293101) (.fork (leaf 125908377215173) (leaf 65427854876743))) (.fork (.fork (leaf 117110136348821) (leaf 4440501)) (.fork (leaf 121510330736797) (leaf 1064700371882249584611597336622)))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 86322064891931)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605))) (.fork (.fork (leaf 4366867) (leaf 69823216607263)) (.fork (leaf 443777786579) (leaf 124806046703747))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58039191) (.fork (leaf 119311441272983) (leaf 643))) (.fork (.fork (leaf 53762445) (leaf 4440525)) (.fork (leaf 138005287166179) (leaf 57629541)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 4588033) (leaf 4506057))) (.fork (.fork (leaf 120406926254107) (leaf 464584073995)) (.fork (leaf 29139004465157) (leaf 47380054034))))) :=
  ⟨⟨⟨(monoC true 29 11 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4374849) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 58384705) (leaf 141304224768237)))) (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)) (.fork (leaf 118207768879239) (leaf 633))) (.fork (.fork (leaf 110512261243017) (leaf 437468783299)) (.fork (leaf 66528305913909) (leaf 57432909))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),(monoC true 12 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,⟨(endC h 31 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(monoC true 26 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 16408563441617887363)) (.fork (leaf 132507057823917) (leaf 87421711769627)))) (.fork (.fork (.fork (leaf 56515293) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527))) (.fork (.fork (leaf 7129) (leaf 85218258296859)) (.fork (leaf 136904835899561) (leaf 106115288703129))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 21 6 (by decide)),(monoC true 10 4 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 33538661785629) (leaf 53975463))) (.fork (.fork (leaf 473711993635) (leaf 103916265447477)) (.fork (leaf 138003542139035) (leaf 109410601984131)))) (.fork (.fork (.fork (leaf 56924943) (leaf 49259331630)) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel)),(monoC true 7 5 (by decide))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 23 9 (by decide)),(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 46734412128261)) (.fork (leaf 4440547) (leaf 4489617)))) (.fork (.fork (leaf 101716973625397) (.fork (leaf 39729766433) (leaf 138003676356763))) (.fork (.fork (leaf 83022725570691) (leaf 466329117457)) (.fork (leaf 1163737994057486516208356474966) (leaf 85214231748627))))) (.fork (.fork (.fork (leaf 16084282273381965851) (.fork (leaf 128108474212521) (leaf 119307817394327))) (.fork (.fork (leaf 56007327) (leaf 871577492225609516479488327712)) (.fork (leaf 44562194537) (leaf 68723570810925)))) (.fork (.fork (.fork (leaf 57842559) (leaf 130303738880045)) (.fork (leaf 141304224768221) (leaf 52615184480))) (.fork (.fork (leaf 131407143526599) (leaf 55597677)) (.fork (leaf 42548682827) (leaf 130306960629837)))))) (.fork (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 470490374939) (leaf 97318524526761))) (.fork (.fork (leaf 136903762043033) (leaf 107211444477955)) (.fork (leaf 1129071441495734758279360872520) (leaf 16404059292234702979)))) (.fork (.fork (leaf 86322065858587) (.fork (leaf 140200551768223) (leaf 4456847))) (.fork (.fork (leaf 54516201) (leaf 132505178595529)) (.fork (leaf 72018749857795) (leaf 95119232770093))))) (.fork (.fork (.fork (leaf 138005018271867) (.fork (leaf 130303738617901) (leaf 125908377247941))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 52232641437727) (leaf 41206341687)))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 4538759)) (.fork (leaf 434381398715) (leaf 57236277))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 141304358904001)) (.fork (leaf 4522455) (leaf 87421576536091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162339885) (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 56318661) (leaf 103915996946589)) (.fork (leaf 113811198713999) (leaf 124806583574659)))) (.fork (.fork (leaf 475457037097) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (.fork (leaf 43433863667727) (leaf 4407735)) (.fork (leaf 53332555800657) (leaf 43219853397))))) (.fork (.fork (.fork (leaf 440421933773) (.fork (leaf 4489677) (leaf 827006209981051255051862458382))) (.fork (.fork (leaf 138005018599635) (leaf 472101184289)) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065)))) (.fork (.fork (.fork (leaf 4473219) (leaf 4538825)) (.fork (leaf 120409073868827) (leaf 56728311))) (.fork (.fork (leaf 46732801187861) (leaf 4399639)) (.fork (leaf 125909316427875) (leaf 54860307)))))) (.fork (.fork (.fork (.fork (leaf 95119231787051) (.fork (leaf 58384713) (leaf 53332555800661))) (.fork (.fork (leaf 139105066770555) (leaf 4407763)) (.fork (leaf 4391291) (leaf 124807926014083)))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 452503003883)) (.fork (leaf 99516876496949) (leaf 69825498701911))) (.fork (.fork (leaf 109412615250051) (leaf 4489629)) (.fork (leaf 467537224469) (leaf 1163737994057491022557568614486))))) (.fork (.fork (.fork (leaf 119307817394325) (.fork (leaf 460020114175) (leaf 673))) (.fork (.fork (leaf 54139323) (leaf 1143928535577249675705230409806)) (.fork (leaf 4522401) (leaf 89618989211651)))) (.fork (.fork (.fork (leaf 4506029) (leaf 4538837)) (.fork (leaf 113812943986823) (leaf 1005271996146404660473263865878))) (.fork (.fork (leaf 455724622579) (leaf 42817151055)) (.fork (leaf 88520954880137) (leaf 53598585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (.fork (leaf 470893077275) (leaf 132503030833321))) (.fork (.fork (leaf 4424193) (leaf 136903762026649)) (.fork (leaf 107213323526147) (leaf 102815008776219)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4563499) (leaf 54696447))) (.fork (.fork (leaf 132505178579145) (leaf 4489723)) (.fork (leaf 1158785629363652716748094996564) (leaf 119311307448517))))) (.fork (.fork (.fork (leaf 51809779796) (.fork (leaf 56630687899719) (leaf 4588005))) (.fork (.fork (leaf 55450203) (leaf 42334217805837)) (.fork (leaf 42145980485) (leaf 110511187370119)))) (.fork (.fork (.fork (leaf 435992208065) (leaf 114912723574861)) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 141304224686273) (leaf 62125695672337)) (.fork (leaf 119311441764505) (leaf 4456857)))))) (.fork (.fork (.fork (.fork (leaf 56367819) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (.fork (leaf 4587983) (leaf 100616656707719)) (.fork (leaf 476933612333) (leaf 1124119076801887445821395845190)))) (.fork (.fork (.fork (leaf 15976165094388424707) (leaf 43756789853)) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (.fork (leaf 139104664330421) (leaf 4571523)) (.fork (leaf 4440523) (leaf 140203773452463))))) (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 48453926946) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)) (.fork (leaf 4342099) (leaf 1049843277505555235159850156072)))) (.fork (.fork (.fork (leaf 58384741) (leaf 4571561)) (.fork (leaf 139105067229307) (leaf 95111044505613))) (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 49796268086)) (.fork (leaf 4538769) (leaf 55220799))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227337) (.fork (leaf 134702591025205) (leaf 40132468775))) (.fork (.fork (leaf 138003407790235) (leaf 4407791)) (.fork (leaf 1020129090227928585098253926428) (leaf 57056031)))) (.fork (.fork (leaf 1163737993836125587323841855574) (.fork (leaf 136905372803241) (leaf 136901614280873))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 44964896879)) (.fork (leaf 35738356211743) (leaf 44535523156041))))) (.fork (.fork (.fork (leaf 4588021) (.fork (leaf 4424097) (leaf 4440533))) (.fork (.fork (leaf 135805190037703) (leaf 55614063)) (.fork (leaf 42682916941) (leaf 53565813)))) (.fork (.fork (.fork (leaf 4424177) (leaf 88521357598865)) (.fork (leaf 57465681) (leaf 132503030849709))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 107211712913411)) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096)))))) (.fork (.fork (.fork (.fork (leaf 69826438291535) (.fork (leaf 16480603444543774819) (leaf 130307497500845))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 1104319288916514748262704726078) (leaf 54663675)))) (.fork (.fork (.fork (leaf 4276601) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4243837))) (.fork (.fork (leaf 51407077454) (leaf 4473317)) (.fork (leaf 623) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 53205321) (.fork (leaf 53330676293661) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413)) (.fork (leaf 42686259806) (leaf 444985893593)))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 58203051)) (.fork (leaf 141304358985951) (leaf 457201197817))) (.fork (.fork (leaf 647) (leaf 55528894341157)) (.fork (leaf 4587981) (leaf 136905641205941))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677861009) (.fork (leaf 57662313) (leaf 575))) (.fork (.fork (leaf 4530727) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219)))) (.fork (.fork (leaf 99515801968661) (.fork (leaf 48051224604) (leaf 127008828317795))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))))) (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 4522451) (leaf 117111747322053))) (.fork (.fork (leaf 61029808365639) (leaf 50601672770)) (.fork (leaf 99516339658901) (leaf 1079557465668652625655670014100)))) (.fork (.fork (.fork (leaf 53332689936415) (leaf 4972718)) (.fork (leaf 53008689) (leaf 53330676293663))) (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4571549)) (.fork (leaf 57105189) (leaf 35737416622125)))))) (.fork (.fork (.fork (.fork (leaf 4407767) (.fork (leaf 15940171481205268579) (leaf 57729796874249))) (.fork (.fork (leaf 1208302022488926717672722595944) (leaf 56187573)) (.fork (leaf 138001260109979) (leaf 45636067449)))) (.fork (.fork (leaf 113809185431687) (.fork (leaf 443643552467) (leaf 1143928535577249675705230868558))) (.fork (.fork (leaf 124805644050563) (leaf 58022805)) (.fork (leaf 4235779) (leaf 53332690018391))))) (.fork (.fork (.fork (leaf 127007083520135) (.fork (leaf 53823291506) (leaf 641))) (.fork (.fork (leaf 69827109511271) (leaf 4588017)) (.fork (leaf 88521223381137) (leaf 57613155)))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 4522497)) (.fork (leaf 4432411) (leaf 4456905))) (.fork (.fork (leaf 120406926319643) (leaf 464449839883)) (.fork (leaf 4522431) (leaf 129207986053219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 448207512287) (.fork (leaf 137997098901619) (leaf 1158785629363652716749034520660))) (.fork (.fork (leaf 52212482138) (leaf 631)) (.fork (leaf 110511187435657) (leaf 437334549187)))) (.fork (.fork (leaf 121509793800269) (.fork (leaf 68727597867061) (leaf 76425118900227))) (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 4260169) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 4538777) (.fork (leaf 124801482776611) (leaf 58399683))) (.fork (.fork (leaf 11545476112387) (leaf 53332287348809)) (.fork (leaf 140204578824383) (leaf 132506789388457)))) (.fork (.fork (.fork (leaf 655) (leaf 112711552868493)) (.fork (leaf 53959077) (leaf 1030033819615609698666218127392))) (.fork (.fork (leaf 473577759523) (leaf 99517816021045)) (.fork (leaf 583) (leaf 1223161534422098876556561989742)))))) (.fork (.fork (.fork (.fork (leaf 88521223397517) (.fork (leaf 56908557) (leaf 48856629288))) (.fork (.fork (leaf 46734143692805) (leaf 133605897822307)) (.fork (leaf 55073325) (leaf 935920755438411884356153589818)))) (.fork (.fork (.fork (leaf 4497955) (leaf 4424105)) (.fork (leaf 58384761) (leaf 4555177))) (.fork (.fork (leaf 140204713140347) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593))))) (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 91818818592899) (leaf 1223161534459014884902752075886))) (.fork (.fork (leaf 121506572230797) (leaf 4432411)) (.fork (leaf 85214231748619) (leaf 16079778123998781467)))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 101716973658265)) (.fork (leaf 871577492225609516479488393248) (leaf 665))) (.fork (.fork (leaf 4555253) (leaf 473846227747)) (.fork (leaf 1059748007188411278803332268172) (leaf 4424149)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500755017) (.fork (leaf 52883652708) (leaf 455456154355))) (.fork (.fork (leaf 635) (leaf 437603017411)) (.fork (leaf 68727329169461) (leaf 57449295)))) (.fork (.fork (leaf 80823433846787) (.fork (leaf 1129071441495703231432567619656) (leaf 132507057627309))) (.fork (.fork (leaf 86322065793051) (leaf 56531679)) (.fork (leaf 54532587) (leaf 1044890913106887354177939357734))))) (.fork (.fork (.fork (leaf 72019286728707) (.fork (leaf 103915460059181) (leaf 138004481663099))) (.fork (.fork (leaf 134705007239381) (leaf 940910596906454227163330347068)) (.fork (leaf 55401045) (leaf 4522421)))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 615)) (.fork (leaf 139103053652125) (leaf 114912724033613))) (.fork (.fork (leaf 122606352326811) (leaf 1064700371365736244199323451438)) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))))) (.fork (.fork (.fork (.fork (leaf 139100905971885) (.fork (leaf 124801482793059) (leaf 5014110))) (.fork (.fork (leaf 54303183) (leaf 4407759)) (.fork (leaf 53331750395977) (leaf 99517413531813)))) (.fork (.fork (.fork (leaf 58186665) (leaf 141304358985975)) (.fork (leaf 54494462076) (leaf 4407703))) (.fork (.fork (leaf 457066963705) (leaf 645)) (.fork (leaf 53778831) (leaf 4506061))))) (.fork (.fork (.fork (leaf 66528440279095) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603))) (.fork (.fork (leaf 57645927) (leaf 4407731)) (.fork (leaf 68725718556749) (leaf 569)))) (.fork (.fork (.fork (leaf 52229017165851) (leaf 4587977)) (.fork (leaf 132507192058031) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 46732801122309)) (.fork (leaf 54876693) (leaf 137997233119347))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106603603) (.fork (leaf 4489643) (leaf 140204578857083))) (.fork (.fork (leaf 124808194449539) (leaf 98416693764227)) (.fork (leaf 55253571) (leaf 53332690001951)))) (.fork (.fork (leaf 40669405231) (.fork (leaf 965653078595662189055595044870) (leaf 52822711))) (.fork (.fork (leaf 35736342749201) (leaf 121509793849421)) (.fork (leaf 4522397) (leaf 57088803))))) (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 16408510665058967587) (leaf 56171187))) (.fork (.fork (leaf 138001394393243) (leaf 45501833335)) (.fork (leaf 69823350956063) (leaf 443509318355)))) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361)) (.fork (leaf 58006419) (leaf 107211175518211))) (.fork (.fork (leaf 4555181) (leaf 4587989)) (.fork (leaf 69827243532351) (leaf 639)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (.fork (leaf 4530727) (leaf 53332555767885))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 136904835801289)) (.fork (leaf 16480616639220310139) (leaf 120407194820635)))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 4407743)) (.fork (leaf 46843117578) (leaf 448073278175))) (.fork (.fork (leaf 114912724066449) (leaf 4391289)) (.fork (leaf 4407719) (leaf 1158785629363639204299945443412))))) (.fork (.fork (.fork (leaf 4358525) (.fork (leaf 51944013910) (leaf 87421443301511))) (.fork (.fork (leaf 629) (leaf 110512261111943)) (.fork (leaf 67627683438675) (leaf 4456879)))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 4473241)) (.fork (leaf 461765157637) (leaf 124802288115811))) (.fork (.fork (leaf 985462536780692576485103419406) (leaf 445254361817)) (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407799) (.fork (leaf 58383297) (leaf 66526426882133))) (.fork (.fork (leaf 85214231765019) (leaf 15971660945005240323)) (.fork (leaf 136905372803301) (leaf 55958169)))) (.fork (.fork (leaf 653) (.fork (leaf 111610833232003) (leaf 53942691))) (.fork (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670)) (.fork (leaf 99513654485013) (leaf 4596271))))) (.fork (.fork (.fork (leaf 52231030431771) (.fork (leaf 4571547) (leaf 56892171))) (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 55056939) (leaf 95111044505643)))) (.fork (.fork (.fork (leaf 137996964552795) (leaf 4456953)) (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)) (.fork (leaf 95115071070253) (leaf 1153833264669796396540917596242)))))) (.fork (.fork (.fork (.fork (leaf 4596271) (.fork (leaf 4571537) (leaf 452368769771))) (.fork (.fork (leaf 103915996749877) (leaf 599)) (.fork (leaf 91819355463811) (leaf 112707257376845)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 85218258313243) (leaf 132506789159081))) (.fork (.fork (leaf 119309428007063) (leaf 56138415)) (.fork (leaf 136901614280857) (leaf 871577492225609516479488393296))))) (.fork (.fork (.fork (leaf 671) (.fork (leaf 69823350956087) (leaf 54122937))) (.fork (.fork (leaf 53331750412365) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 4473301)))) (.fork (.fork (.fork (leaf 69827243728959) (leaf 455590388467)) (.fork (leaf 1084509830362490931463398277174) (leaf 5218380))) (.fork (.fork (leaf 53582199) (leaf 1138976170883411369896696709196)) (.fork (leaf 470758843163) (leaf 89620063739907))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495734758279361364040) (.fork (leaf 69826438291503) (leaf 16476099295160590435))) (.fork (.fork (leaf 44535523156043) (leaf 139104127393965)) (.fork (leaf 87421577486363) (leaf 463241732871)))) (.fork (.fork (leaf 125909315919971) (.fork (leaf 54680061) (leaf 4301323))) (.fork (.fork (leaf 58384669) (leaf 4407803)) (.fork (leaf 4268551) (leaf 56630151028807))))) (.fork (.fork (.fork (leaf 4506085) (.fork (leaf 55433817) (leaf 41877512257))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 110510650499207)) (.fork (leaf 435857973953) (leaf 121510062301261)))) (.fork (.fork (.fork (leaf 57269049) (leaf 35737416605713)) (.fork (leaf 119311441764553) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 4506089) (leaf 56351433)) (.fork (leaf 124801348558915) (leaf 5218911)))))) (.fork (.fork (.fork (.fork (leaf 54335955) (.fork (leaf 4506063) (leaf 62128917192781))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 141304358985919) (leaf 4522391)))) (.fork (.fork (.fork (leaf 55827081) (leaf 43488321625)) (.fork (leaf 85221614641283) (leaf 440690401997))) (.fork (.fork (leaf 136905641074869) (leaf 472369652513)) (.fork (leaf 38655893521) (leaf 1168690358751333830316596461656))))) (.fork (.fork (.fork (leaf 4538755) (.fork (leaf 132507191861423) (leaf 54431396159491))) (.fork (.fork (leaf 127008828055651) (leaf 55024167)) (.fork (leaf 4571563) (leaf 140204578398331)))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 69825498701855))) (.fork (.fork (leaf 139103053717709) (leaf 53002939)) (.fork (leaf 88521357615255) (leaf 467805692693)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 66526963769417) (leaf 26941189365777))) (.fork (.fork (leaf 15935667331822084195) (leaf 1010224360840251973481186525208)) (.fork (leaf 460288582399) (leaf 138001260044443)))) (.fork (.fork (leaf 4342113) (.fork (leaf 681) (leaf 96217938927759))) (.fork (.fork (leaf 62128917192783) (leaf 124805778268291)) (.fork (leaf 475322802985) (leaf 4235779))))) (.fork (.fork (.fork (leaf 55777923) (.fork (leaf 43085619283) (leaf 53746059))) (.fork (.fork (leaf 4424141) (leaf 138005152948451)) (.fork (leaf 106113677893785) (leaf 40133315338245)))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 99513654485043)) (.fork (leaf 136903761928345) (leaf 4440451))) (.fork (.fork (leaf 4473289) (leaf 102814740209691)) (.fork (leaf 56711925) (leaf 47245819920)))))) (.fork (.fork (.fork (.fork (leaf 4358465) (.fork (leaf 133606032564323) (leaf 132505178579089))) (.fork (.fork (leaf 137997098901611) (leaf 58384695)) (.fork (leaf 141304224768245) (leaf 1158778375661147563935220793428)))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 100615582834823)) (.fork (leaf 42414448713) (leaf 110512261177481))) (.fork (.fork (leaf 53401953) (leaf 130305886822477)) (.fork (leaf 66528306044981) (leaf 80823165411331))))) (.fork (.fork (.fork (leaf 62129856897103) (.fork (leaf 16512158879041675419) (leaf 138004481728683))) (.fork (.fork (leaf 4571545) (leaf 56498907)) (.fork (leaf 124802288148579) (leaf 133)))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 54483429)) (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 478410187567) (leaf 37933755179011)) (.fork (leaf 66526963769431) (leaf 4407751))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 55990941) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 35738221977645) (leaf 112711552966797)) (.fork (leaf 57826173) (leaf 134702322573365)))) (.fork (.fork (leaf 134702322065461) (.fork (leaf 91818415939715) (leaf 121506840682651))) (.fork (.fork (leaf 466194883345) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 139105066262651))))) (.fork (.fork (.fork (leaf 4522489) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 470624609051) (leaf 97318524526737)) (.fork (leaf 1267728283084220669928156954752) (leaf 89619526868995)))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 102814874558491)) (.fork (leaf 463107498759) (leaf 792339658304644129070137147424))) (.fork (.fork (leaf 4260217) (leaf 72020360470531)) (.fork (leaf 95119232573485) (leaf 138004481400955)))))) (.fork (.fork (.fork (.fork (leaf 4440549) (.fork (leaf 55417431) (leaf 4555189))) (.fork (.fork (leaf 41743278143) (leaf 84122371432583)) (.fork (leaf 53188935) (leaf 57252663)))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857)) (.fork (leaf 4587991) (leaf 120406925860891))) (.fork (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504)) (.fork (leaf 56335047) (leaf 124801751228515))))) (.fork (.fork (.fork (leaf 5014111) (.fork (leaf 54319569) (leaf 62127843418185))) (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117)) (.fork (leaf 476665144109) (leaf 96218744414351)))) (.fork (.fork (.fork (leaf 141304358985967) (leaf 1124119076801887445271303995462)) (.fork (leaf 54628696190) (leaf 132506789404873))) (.fork (.fork (leaf 55810695) (leaf 43354087511)) (.fork (leaf 440556167885) (leaf 4538829))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 472235418401) (.fork (leaf 4440499) (leaf 51132995575837))) (.fork (.fork (leaf 38521659407) (leaf 4505987)) (.fork (leaf 1134023806189564056888371396682) (leaf 140203907735759)))) (.fork (.fork (leaf 4407707) (.fork (leaf 133606166782051) (leaf 114909770817673))) (.fork (.fork (leaf 54893079) (leaf 137997233119339)) (.fork (leaf 4211027) (leaf 1247918824308831417896466317432))))) (.fork (.fork (.fork (leaf 58384719) (.fork (leaf 4506027) (leaf 140204578791547))) (.fork (.fork (leaf 124808731320451) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 4374793)))) (.fork (.fork (.fork (leaf 134702322327605) (leaf 69825498701903)) (.fork (leaf 4972590) (leaf 4407687))) (.fork (.fork (leaf 4588015) (leaf 4538781)) (.fork (leaf 467671458581) (leaf 141304358969585)))))) (.fork (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 16404006515675783203) (leaf 460154348287))) (.fork (.fork (leaf 138001528610971) (leaf 4292961)) (.fork (leaf 679) (leaf 96216999387271)))) (.fork (.fork (.fork (leaf 54155709) (leaf 1143923699357457876775989264462)) (.fork (leaf 62127843434569) (leaf 4571565))) (.fork (.fork (leaf 4465183) (leaf 945862961526514563876414799934)) (.fork (leaf 118210990497927) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 53689057392) (.fork (leaf 455858856691) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 119310501748873)) (.fork (leaf 1138976170883411369896697168012) (leaf 4555249)))) (.fork (.fork (.fork (leaf 4407683) (leaf 4424137)) (.fork (leaf 16476112489837125755) (leaf 102814740275227))) (.fork (.fork (leaf 56695539) (leaf 127008962797667)) (.fork (leaf 54712833) (leaf 137997233135739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1158785629216065251710269030484) (.fork (leaf 100615985504407) (leaf 42280214599))) (.fork (.fork (leaf 4440541) (leaf 92919001391241)) (.fork (leaf 53385567) (leaf 53332555735117)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 4522393) (leaf 124801482776643))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 478275953455)) (.fork (leaf 85214097530899) (leaf 119311441666247))))) (.fork (.fork (.fork (leaf 132506789388489) (.fork (leaf 55974555) (leaf 101717107974297))) (.fork (.fork (leaf 43891023967) (leaf 95118293082253)) (.fork (leaf 1238016210762704572061983604852) (leaf 57809787)))) (.fork (.fork (.fork (leaf 39058595863) (leaf 4473305)) (.fork (leaf 78624276406403) (leaf 88521223397525))) (.fork (.fork (leaf 466060649233) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)))))) (.fork (.fork (.fork (.fork (leaf 451026428647) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 4407723) (leaf 841863304062557166928214507588)) (.fork (leaf 139105067032699) (leaf 4358523)))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003))) (.fork (.fork (leaf 85222151577731) (leaf 55237185)) (.fork (leaf 109411541508227) (leaf 4440477))))) (.fork (.fork (.fork (leaf 57072417) (.fork (leaf 66526963769429) (leaf 1163730740281207899548793618518))) (.fork (.fork (leaf 136904835670185) (leaf 56154801)) (.fork (leaf 45099130993) (leaf 443375084243)))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 57990033)) (.fork (leaf 4489645) (leaf 4522453))) (.fork (.fork (leaf 66528037642341) (leaf 53286355050)) (.fork (leaf 55630449) (leaf 1084509830141125496230477217846)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 4489713) (leaf 97318390276241))) (.fork (.fork (leaf 67626072694811) (leaf 119311307448473)) (.fork (leaf 107212249784323) (leaf 61029808201775)))) (.fork (.fork (leaf 87421577420827) (.fork (leaf 127008827564131) (leaf 46574649350))) (.fork (.fork (leaf 447939044063) (leaf 141303956299993)) (.fork (leaf 4440571) (leaf 114912724066501))))) (.fork (.fork (.fork (leaf 4555237) (.fork (leaf 625) (leaf 767577834835439091427274276902))) (.fork (.fork (leaf 92919001325703) (leaf 130306155323469)) (.fork (leaf 67627817787491) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 53332287299657) (leaf 461630923525)) (.fork (leaf 445120127705) (leaf 53331750395921))) (.fork (.fork (leaf 127005338443943) (leaf 58219437)) (.fork (leaf 53332287348821) (leaf 457335431929)))))) (.fork (.fork (.fork (.fork (leaf 649) (.fork (leaf 85221748859011) (leaf 139104664461493))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 4522395) (leaf 56875785)))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 133606435217507)) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 58384737)) (.fork (leaf 97318390292525) (leaf 138005018534011))))) (.fork (.fork (.fork (leaf 97318389293101) (.fork (leaf 125908377215173) (leaf 65427854876743))) (.fork (.fork (leaf 117110136348821) (leaf 4440501)) (.fork (leaf 121510330736797) (leaf 1064700371882249584611597336622)))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 86322064891931)) (.fork (leaf 1010224360840251973481320742936) (leaf 106115557138605))) (.fork (.fork (leaf 4366867) (leaf 69823216607263)) (.fork (leaf 443777786579) (leaf 124806046703747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 58039191) (.fork (leaf 119311441272983) (leaf 643))) (.fork (.fork (leaf 53762445) (leaf 4440525)) (.fork (leaf 138005287166179) (leaf 57629541)))) (.fork (.fork (leaf 53332555702301) (.fork (leaf 4588033) (leaf 4506057))) (.fork (.fork (leaf 120406926254107) (leaf 464584073995)) (.fork (leaf 29139004465157) (leaf 47380054034))))) (.fork (.fork (.fork (leaf 4374849) (.fork (leaf 125909316690019) (leaf 54843921))) (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 58384705) (leaf 141304224768237)))) (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)) (.fork (leaf 118207768879239) (leaf 633))) (.fork (.fork (leaf 110512261243017) (leaf 437468783299)) (.fork (leaf 66528305913909) (leaf 57432909)))))) (.fork (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 89619258433539) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 16408563441617887363)) (.fork (leaf 132507057823917) (leaf 87421711769627)))) (.fork (.fork (.fork (leaf 56515293) (leaf 54499815)) (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527))) (.fork (.fork (leaf 7129) (leaf 85218258296859)) (.fork (leaf 136904835899561) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 33538661785629) (leaf 53975463))) (.fork (.fork (leaf 473711993635) (leaf 103916265447477)) (.fork (leaf 138003542139035) (leaf 109410601984131)))) (.fork (.fork (.fork (leaf 56924943) (leaf 49259331630)) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [118368613908542942973958,984185451737702101558333458,120139825651574157971476,984185451792022408108281878,120139825651606370488344,105665760641232717844510,4376341768697282874661108975269075587139,64095750325580225478420028559436,3961659608259595000986059673678,14383355602767951,127596536630518583382,116292382422731106390103,8451416384296620163979120730,8448998237527640862274719836,38133178422389894449331625460338784,8451416384296690532723298402,559878120757257931113495510918467714,4376345500660649946568466981563312214152,147384471699,109803245716,78929162243978103665840319288393709218534827495576,65881030035048251191742142430974112,8212023098997335974059544738,3822993396831870252159535780003,36775956644,38386765989,38923702438,40534511783,43219194024,44830003369,49125494954,51273240747,51810177196,52884050093,53420986542,53957922991,54494859440,55568732337,56105668786,56642605235,57179541684,57716478133,58253414582,59327287479,59864223928,62548906169,64159715514,64696651963,66307461308,66844397757,170744811710,7933077041195102842633949375,1901354979521,1907260625090,127989809984170758340,70363060031578063471875343061198,15624128417435855,15575371702440144,1038482444534174224814291,8451416384314775299976958191,303476245283290184458277108,7824191961460051536177631478,14334971185565950,2414432684983263628590879497600139828944789905182986,1761687081227,6992121105294975251100876247309,122688147727,146312696080,170726461713,305741993610885359085577106872766697746,150605435155,145238757654,124298760471,146312433944,86238722273439383881367815941645631050595296612641,147384996130,7824196683826534405822845221,281811264703101614960239757234191733031,133426352425,37971087502987729356439623719227695,114098213168,88065688506734300762017215771376346345883749060920,4375833734901530607620329944518863458629,118260847290719539527,103009051139467647226184,121467608145554379086,117432083801528930652,281815159004974887521045105129060307294,2003742097826675095729134933089820612137311,252573684006177816238196290913606439264,300707184746433506198922790395136668961347834224,8153984033592630577723019635,125910552949,8560440773122258826367439226,106551312390378294972795,281815158975264327168581929053797486972,265865153430275555696232120871325012352,91719977986751634469926901208583196203020626432391,150606221705,1840079802762,959924146214113622600290700,535943926570914310802371699988861325,539513630661157004796986416215200143,543083334751399698791601132441538961,544868186796521045788908490554708370,328339924373105307060460657119346495891,89162127092199144606650601701643293897115918668182,15324652449206682,1797660381597,1803565961630,15320253865824671,37808897559263344393583656522289571,340303219753805023871698071311899169189,20182292932555094292246288791279929949570115919937638824,1031704150026294503215531,69236481321630906087779769586094,145237709231,1798198038961,547203061275896807994572297112228292,1798735696325,311057201673539447808240220712296157639,150605697480,148997968337,126769088193474859475,122729011869162672596,567164715057864448183450861143331286,1846523040215,1852427899353,121503641340619854298,1834710438368,306806014093868873628156406454549713856738529763,66797251107861335191704340107755,15478992077165038,1028742545615871454319089,1025495918658898573234674,1022249291701925692150259,15223485031092724,14634074856264181,14682453367886326,1786386158071,14682447462109689,145239020026,281811021314183953288591506789509632507,49968897208061855506675728598146215607379275927428808769184184622054545693683585533,121467801659600867838,15474204284391935]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 20889584217577266918155617141687653774505161440561880025669436763016042395972270852319091734900860911322660205225099210906334601808768960365057441791740746450461893367869460534287695875786426683701117188879294988693605847035436437773149000401878919112534212613408967193450858741174454504962043050066343630528313769604139659810856342722172856635706104099676464060830554383292446796016267500026286206474318716384760006332250396893804923413546963664748072051488328277902299787565738201997015518706638395186826175420843948673409456809192799633848108821895039376741778545164460411489100233124540974295536201969667670080114497744469724214136321828465654522684495380758308464161771550912415697948752401535900468840481054452788084640556961296594857571937743963259989522543234293126967943125803154277015712088326828957794628766320996102609495950286205600761749234230277349219546487851172671212691718667519238752393492244391612818425609350519885812176075990502971910269277981130670755076094346102682215874594441890332337568876202722130582603820517651478323418263704532318117572750720678269730087036140112417606396245669282370391558710385259909832222403861769877836855218196534565759736622045524279691687013427099306306039436036777740724902361119355079831856010735583895954558532500380284529813488786487082047554985014466613612305298365642071811358361340740954159157740243649619754009125716386525010340544371282731407516391637745027299722322697936878305270207866912475045035524041419377518879515002862835607232173090834019008767268410706044056322595497690572644858282069452238725427474451227725961590489521117422869411996596799641894476822004873831392683690947370793686996029091479690066092196883912202870724474798941890993366556955132733306181394936646812236755474066773863179219844853170129918381497648923411081800989879736355819241775442761127577099520993088869313903887987716700385221699796575716149392397784259193639009914236356498116162181882118786112817333828652856740605266213693101058799026900995577039574173075973029488034738605493385675788515441035503831857549751496574625696437292744668832444187087358705673946975921216361774519645051079925582949948230245195542489092657894009481813193977647123921852315734332416929754202163249233486040361202593347844926266120552422750885259909204317434235998519972511288979895944257765192060843444199814079743382814010787103649512900604884273712387580359470666004348654915141759801063949008926220177154864124102342428436753288659429919861156602989162517350044811606099060775875180912101737305837184588465086398106501277090986771087524697531910389676611326908727209506476535498196073112118014911235101507845688185154167121619431786328131737405971172757847061899101692482738716006090335651072524724642364107365890561161828445286042454518210085702760676405428517444380126319968828658612530476388096156399811293979014177275430060362202998793330672286880182539839529706016954228494375230386691145409908239144965333389345644608575785520403945005681643525749814003145190843021467427708043769973795323532929546164068136124093417841514120849710418763872789272660988247596275137932086149364062720182377773408168235456816597270740735132793187357934025059195381677902798003867007167213546960611922792420050059638248035105804689780106911783173149567812521908974057988265003441679372151056434930257066)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [15421421283807744,148459786758,123125328636371276301,15131114779873806,126764729727234609681,4721985020816235739213540194724495856155,70581075010332554258768285504032,567179788214572678761046820105851436,147386044973,3693336544184603183,4615343940339763719919879950900,148995609144,122688934457,15025548778312254,148458738243,147386438212,311059716959742275538589418610991174216,14928779943711305,122296565148254540362,135573836364,127161046494980149862,1051739115552189626389095,8398524109233535368553402985,8345329897430965788102201962,4406449951068604389518596624546099466859,126372767029025149548,8371927150906203168004215405,4435693453753703026362570554606297911918,4479558951170266225448576537063611011696,27585295333006009325259093646643825,305740289611161949215212099532488086131,128386126751916298886,8451413137669663191098036873,125911339659,45110495644783211040979675639321228,90989004122520579011121121537226811674958311461518,1041729071504341245629075,121503834854666343061,126764681347112178326,123918058929422537368,4971874301383395579727426818713,8451413137669733559842214555,2003697565037913247747891979933003128672929,127161042247548441250,3367337155829698736964179202723,68800059097207241285037682954917,90989004122520579011160741663113041916900956967590,88066000728069408861265608118170708138271052141231,69235813985132034476676201386673,20402606773,8533844405090736984523903670,1870148244151,41945271053836209382297112546185913,15122317612913338,69907439983678096490954147074750,70581075010332608579074835452610,225985960004830868458990729612585734851,20589403074207529472151292857833917951619998830137348804,15623750214062791,271179793743935201531046476141237637839,145237971665,120674974606304744147,69235813991036703948119510979288,4736615763168766612058005986942802563803,38052217102712429733446032191787741,14730843690865374,69235815202176403069772645077730,69235818830280045900932190638821,549169008486529847832570688017601264,14590089022247665,303082401606292808860307489078749958899,15623756119839476,4179563652427549416711757435637,82949852973047826185738552011429001487106198213367,76006292801014731719675900597689718104484476097274,76006292801014731719675900597247140372899712733948,46710264573,281811021314183953288591506791925551870,10544760679936603473853315212648906312772627645026632045326,148457952015,300614889263531903454988079865652624839596413721,14827588903342874,1045270882404120682926877,127596536656289436447,4377674729290289191532623603213304697639,36696158793412051756081438883673414190601001,300704310045651759818437364101932021663586685740,1822360900397,1038482426519775446143792,2504646386298111504377845128535401736278836,69927249525980883532012458185526,36997412994932236559293698757727033,1798197318458,1785849221947,1051739561584473791107900,576495316749756603471949587488772943,14179337922351953,64578777929998067599363836842855,305741993452410899726924217510437196670,37484250259842012524943799266415489,1845984662403,1038482372476579113145220,1845986104197,1857798706054,2579132422782734257734509534039403179890805988987793,117432079554097222546,1031663868564554741027731,271180036934751020713509114522490377109,305742804907268296669350351100885472151,1031694024579704590013338,188762951406608727174109169737261257627,36707436011432756142875011244777478044095388,36843219267795362675362925625846748806222764,4391787066999378865508989894490392204209,91502756718602864931140991584341632781963547695409047832997634246808508,30506011840789485154589468643824575,64987088914085874998857036829632,3070233959825051595828614075329,8451637450077511537241461701,14836409692427206,69927251863552292394157164565451,67237149145334869059041965596307346540899144569805,311059554541992192645243296406311113682,28052094519704157749233610829226542745906085679130282777000076758233486312,5988528111917359960012284048749712886423139520675537585947838829361546440814793720,112159807061185119556601,17263406711841468183006829787296257034664887301905174664191]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 423678953860547780600617810300268866835061394739268533642859310687229237408885224190006051704311463865458749305626601852629674540838913119572701588781392190774804064833590493871302593879943068863602190532058665649684646677284941475267592294123387427407974966052859252321894421919996400953452204003003970399025328323254407319476345522097431256992951807625779298415238882196173829362328620411262602274091947635856673535012886130056908050461635833970953678044766988278468865670489322145108193493153217946638987939679014344447645643124818464110243083544766840864302606238033881533158971145253926889453453258149375357015375196007512261270747426115050154863882439612570276501134869608283892033174509729154313886093331060188918484288829396981363777844290851333422499940682148904485125701634950491152315185214767045926462477172140911664043547741148240021348919798996693902855741029014156849071042756177116387672266338137213266612839916666229821245703180036941658601100629062491612218026768565550292699978610960407783663845999101428906612833620667772408766006392121688273552251425175548075526456398990292944664268818685584068177986402291672022847621723444178775507197339728857929680422955589771224853932209865518323043557005078516493143110959088086335810408853622840691633098988182883551944578269156742726839546122865449040268529238946583806811433847814143295554804693532178309289901883040345299122665523389800278365449099396416968254203008748581378290250609348403149417389701330458697870678488864741518727705861742446782379857866104872171643736820511809321324188159213863263779368474217118936528026553835566490154670375510724479562412769285420653062741380751544104252907523428451346386992627819417075889041997082033200639966842293397242735355323889625226308165492750535847619002323062898113671860594310681180801492613385254560814350188790542845430175249118107219299783703231119564797378831994361699976566870375524072169806751422496071254289212759237148049778223054608594421739579094182946050508345822614268302707728492114566482925059759126617466847016393508139423094246885007412710304243035239441956359968333988786477740085200168661691944555905157640943120138021188239075671329994243389617101786943062154365825259170995414761686931281574432082185379168741467490285933908846698311299572464582460209550401441566990214720581598502548032858745360590983539306414346081612792665630571536839527886875431641037631350909206068907924730364515481725445661575991996950629192199638692087562374312355473498209961414580780749299642181445303604606675065602225398569602083501702339508624668933456690272034161100896744603214715070047758068097100171749342347522084824522547132797257565053517542680199245534481417851185415250245863079436764415555096435389264041314019401412712268909729135134790144639389114065063107696202097239151339590661184424857941731326680610741844440750052077861955641466462613993867004994887994318650116296002816994374618103738690813712270180510276085470755574462842404713567612113701613409465272293675595135216912191375177918723959794459232960222272469085154047474678014152970899575980107208047172238095432684408242460641448919862236857001781596432393735050385114347824153647407826260801995878091714177640348797263445788336886995924283462721182989952834397811247353558667219957895171719688535987477864260591442142527695006554930290360033712157921072830353014)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4716002118546876019888453395523876251143938375605649211264678245851877048562197801742535079918776112300266648,2504638410930206115896554092240310257161370,4391785119888056914948629195554268746911,7879807271528807347859330212,779403673989005382328854440926159830301278270973784784040879525730854212811,36957490332997275141724112059820146973316310,128386078372599272667,36957490333646312249040965513386459014468838,8156659550091542019687159041,4510083166089605104242175311648628249860,4539326181996873253446059066974795830534,4553947689950507328048000944637879620871,4583190705857775477251884699964047201545,15276268031677709,8345251977951424170941322517,8318655609919902329097786646,8292059241888380487254250775,8238866505825336803567179033,14735224557114652,283144549279841255679351079270186554657,4575714142308998702820921644322,9833197860365142662722582444608522269206364668666198791467,5358039045545741793034449818925,373572926939855612847598104789332007493302650327950485831642092850,124314375698778887477,559878120757249813249022404493907261,2308597880853466532602515460541891543831871,36957532869591214473665751888778700026647886,3961699507091521129016755230033,4337971620718603565688125330770,274454940333379726998607193,37971137029051781328765050830296410,148459984219,123918058931033347421,303467979844908465599124834,69235813991036703948121926899043,8451637449356935600889206116,34400759434139228051697736707478885,244591987919657472651088183427325138278,27585869709377320450984302746441065,3723878398533908730527935632746,37970849813664483375029323816408428,37971156855437289494456716139042157,2003697565037972678541626956961000713524590,36997363477330665144080504037938543,3961659608259324778411347678577,2614616411533125878225601500530,4912437462133768681051288769907,4516285764802221305012859180404,321692972949234104031969997296585807221,3307908780684068547398021354870,236621000826574076888484617188686304632,3248480404358026903089244673401,3307908780684086572791647114618,332327446071478709594743429250420479355,3723878398533908756916214699388,4674761435005335321266385851773,4120135278462438794664872514942,288462110706147077643479683010251003263,3723878398533908756920509666688,4516285765982939033117445461377,4516285765982939033117443495298,4516266421989107470946063881603,4516285765982939033116906624388,4516285765982812925730270483845,4654951975344502349295367427462,4654951976229964090230274463111,4654922961124831598195174479240,4635142517454610866996138087817,4635142517454610866992379991434,4635142516864261006841076127115,4991675297235325671585865274764,273838817444890227954842297307277170061,4635142517454556817199781778830,3723878398533872701730916668815,4338039321449963725853593114000,4338039320564501984921908876689,4654951976229946064833425905042,4833208089955706870690890388883,3961620920271913868842934474132,3961659608259595000986596677013,4575694797429831507103957063062,4575714140242945341170752361879,3367337155829644687171580990872,27585315112239720600590357585597849,11107018054345552226680508951688139331301643676,10527187777519456040206032219439163946605876637,10125714474249002219938788087332641783094023582,10883961594388411895531333902915021234911188384,4421071459022238464120538502209183258017,14735242274248098,1762224018851,1774036620708,1810011362725,1810548299174,1834173502887,1869611308456,1881960846761,1894310385066,5486784809631421341623958738347,44947780779418154409083135273932204,44785719597174923942692205560665517,44947978874004137306083783570953646,44461379309302662587322272380753327,44785977091124784314196519618745776,45434994447018386152554990564087217,44461557650050641426996599906440626,38803181887362579871762539768573828396357043,43486734183713736334517103643923892,38803245693227757678421519636638503999542709,4736724327786593931330864671223300691382,146312369591,146312959416,5397653126802873961831221794234,44217812128272677170821682524657084,44217990394058842542234905365321150,44218069622222537542325996582737344,44218049870799285927118155486926274,44218168734806821381909232891008452,4331965884616514659564781777939880580551,7883151592712914041070687690,2836760639152245844196677129530331121489356,138792244685,145236923854,145237448143,145238234576,145238496721,145238889938,145239807443,145240069588,43893095480028267547037878207059414,43893293574614250444038526504080856,43893650181148394655126076870432218,5556109451831402637018309694940,45515886342906384077954306606962142,45516064608692549449367529447626208,142549751265,2891205817859595998350817066719414035322339,43081085991640702926038158618203621,144158528998,144160364007,147386570216,5437267208060006130627993769450,148459918827,148460836332,5476881289317138299424765744622,44867027501375695995801217406473712,148998231537,45029286778204909359192795416761843,45029366006368604359283886634178036,140940973557,125503519517135869431,125539552712201344505,126296249811261003259,126332283006326478332,69235813992955435547764557420031]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 5847064004172966762637829488894637712134989848630208719140749060515686583435739564635889316594001414862225268398459233218505255041574124611521265571776731941440610107498885418349785749948910277510941193323055353778875815371388743402436512676155431780054152056225750152974526460424768818738486440771801509553356569654128089899628038485685921576501617447124974945291589700352217982057922185340875734138975119137408558974473608519394228456457865478330165027348436908265408115784826770345408956948048697523947427942977852909503775649148110291522314396500886265977289609629599452193199102089176363952943563697343660177389093356340893378485385991050925192092577381988344049734665272382729609402247814248035145881659817409951642638016544315715549960895126458093534145032730763352370827537260606840817932523684536402543953015956571000927948124299232743907961283124792628346824821153786098330374475488847629665483385573199556152881953069696674401543786580341513255025775942998436470349742975571050892898623847108441885853249620999966024079049288510351203239907875746705622677575128234978268002651783414026202833893329625752681572741326102502330348910302782536575360926437075331053955121670232593463029225938110682839696551655615302747446648766509162799090965444393082342235700710669005298041562170251787301353310798878747136278786475206195024331417845691287485943285665316415520576323333645957253499870327266239863560278401429581561617619469214545214789709328957675433557376797682014000407371153291309022729712624043483082298830207036078765191368991225731959864172005598505843289685904536090806068865234234475877862037074643705360712477719564339796656856588456286717693045558426357210557746169121471707235133665489982850375671705123853488159647792542855523037941225939300543190986616744907834524910834484330389028450416369540329568674296136577116379092402677049906238296478776802783061915264327018166123326292306317261951094979907381096319436762693078378839117314231058449576696042687728164188037526135143122075828650937783907958700665681074725324488088416374740075027559901953323515704568688798270001876770751497832818301905534610351882963656018947913685349895145312579161635649916194678735902371052934820023192505337933624624570735057747675675962745837589205275199528521843166597033000993294440244195801800273133774000745679062856639016475385870384717394891813961137167615757382135834998543275024699240650161278303434988789823540084518699751703085546192763743337154406288291325410873631534170251733844298096979660137986740554306378781200476541000547665273885798527490310697407284321511649557416610211346875447831114456464660531469693727989306126572828342102478853451596671506293022306171263019321174232802973335582111148425372254231124369315307253489338097036882852756186180911408914284372189199965010424356108638412885280192361197668488124849835599932187657347707888158390096794847624578335792151458710088416221654959335649015090112668030377379700127510556009236798264328087601893922987925093558310579834554240063133580417246308968100928004257576659155332687268760130725251042023411186976856506756385147409642835830195346326873525512415487995259047362948486668645851415384745650735566487301253640328037383711750441651799598360387475511712829162864949640777525829607970432880075400970081217849726386980641381994678365108394327870062761394285452242277288873788432556206388964908650523166972961617650174096889035559329191166520)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [304718471399322379978114015802753807876628780545,124314472455802131970,558093268712135992523297119877666308,127989809983096886789,8615846824533484254498002438,123125280256248845832,36843219267795729181776880734129774940722700,306680969643900299284082773380407430334061319694,554523564621892117937061686239761936,554523564621893003380777224298436114,306681002311007523753596387750067996978967582228,124710789224084608535,125539504332078913049,4586521565243464228630873813984763254300,125539552713275217438,4601143073207005451210001295472451393057,4586521565253371375722615702271308928548,127125013299914675753,127989761602974455338,8533633080181671171888518700,118296880485785015854,119053577583770801712,119089610778836276786,120710959421247788595,36456603330169700518332240666495774925887030,120711007801370220089,36456607317853687880333414295604730815157819,120674974607915554365,120711007802981029439,2447292253284708053270517670192616173474352549959234,8100778310805555430850565701,543652193074331871110774166021543495,2463369306589456000296122675194262613427158792640073,3049092192575986951805936803254530428999243,2967424424514961720574726897470906058249806,2989202495997901782236382872346539223782993,3021869603222311874728866834659988972082775,27422946905149826026989548906583642,304413576891686011279253352534727824989,3961699507091521096030601090655,281815159004980933183323050757386933856,2308629782568803804637782431802339120911969,281811264752620426047860531181550573154,40080557174451183692190109838808676,40080557174451331428278888808519269,36186334530543126292360011998664295,25962752021863695240988311486994028,38620203875945421084130078857467502,36835133924361464179372770690438768,36835133924361464179374987161998962,40729594281769217737377141439010419,779403795321929420965303165264967524356052854979074974616083028019633034871,3005520094411442905564027346306787143685753,2983742022928502843902371371431153978152571,3016409130152912936394855333744603726452349,2983762629694529639861422054052716298442367,3049097510705073143356518418895975847990913,38803229741518084215638617454737763683702403,2967408469316297797656129390274429104002694,362234994638955640049776236956856424073,3054520755248058044302753289776961766135439,3010985219048204716938492022647257755358866,3021874921351398066279448450301434391074453,1366734175297402195261932015607700364072599,10750206116544714448488429659591839153550268058,90989004122527890414204376580424069034048866064028,9278111914186125189591546844328878103845934749,78929162227644550053635273042151728061809953347230,249905248999732955276525489797707044515,269850890078505622205132797574035642020,199138920914074981077034114235669564068797784888998,5027127198376538743491293420071306101114084260039956993708,8207632574555172661975951406373918421694551726,9833179898875216803956658095132899612981051190829436901044,2447661063330048512720323292452462393105861654451894,19721992341941682805469672339437155862404489917459699388,528804409451703547040136027015583426,69909253375505328485190044751558,8533844406189608695457748680,271177440578341782070598846770808886986,69691375927705657841269740213964,271180036964486970131713954655714940621,1051738321682768973371093,38133128897534620452421466362975958,37808897559263049245764245520979671,4269898485917488857,10005346179083137239206825704513470441249777844325100295901,8424816769656296485252339422,8478009210553279853588748002,567164715056655078543100153860986597,7879802549162324478214117094,121467608145554380519,8151546701669182551683340009,4601143073207005451210001302069521159917,4601143073197098295116248308012542858990,69909257002875334939249959606000,8615847119681389467405227761,32453915548341664379848678221158130,68344497162750221343874805241589,2463651767751917338978543133861146590904469015336700,317876058045839865010221306329915910777189340925,37197091655903555151943967612410664847513342,37676166691284854024909020172419562482013953,565232676908339335781865885956937501,36711272118320581805234073728503995969935139,7965365632176601307259180837,294727530659368134573613321104687364525334304551,294727666776302586936353454073241758413459920680,2308641084900990620323822835560223750756137,1051739150345117590460203,8534839054684247048303482671,536331471165347983835383557687187249,233962301564954213651421278132505646898,20586999988186794760445453190219685738371541200657291059,1017796322570415821774348220733730021187127873902843700,11107018041715046382712558544649368930302039867,70580908382810644895949970020158,2529137504543194253900765099581183598892506882873157,40242687687381390667784776989448007,1048517509072986083399496,559878120758468183801602772959041358,32535322462355480378041288624576335,359576782283967649014792691971842217809,69691383183181126840222597322578,559878120776602071095822210579634003,44866611522087620568610942036580181,317876188718921790901629088863432749535462856534,8425041082045989695397926743,44217574414771062262949809348253529,38133366595321380386980485113419611,3010980567156293577258751758876491555903325,8424816769656296485252339550,8478009210553350222332925793,658560318515705160008296009703722559315198462221195107,2945651004599384541626406700688271872792420,311059879060554316209290791732513970023,112692685562221422453917425194896618833640752834509375247128428,4599141441807194467726730384687411337069,1404067682865635232410713504597366716720362813429361222193616752,8369199393371902084001929073,2529138307680374873697477509778759247929756597983090,123088908409454270325,4601143073197098299838614790882188072822,529029348126754341461529853155186551,528967173823801500350312576574396281,124710547331526498171,764497384704977834366853194708091715272974982563777199581806809716523636623,2504638410930206119524807686988434405169042,562238001002693724645801250153673945626547530337336104793565985828047458452910488847340594377095968298922,1041729107541934894618539,21332300052440252241552830420125705649742849386298054575,38803181887768465757996441042413848699213745,1048517509358860717889458,69909257002875335211928843458484,35992595757355259388912373816960181220775861,35988392737945799721885320467704800186832830,576495772315336434556851234006439871,317575187612870112220614495807926323151355505387248501432222199216848342676290345186791998232563920513962369328293755452446433539816265722,69691379555961108270352457865211,8507248038050211569595914237,151130043800711856498579455]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 201561628694544640476256377716474341388513499911824662718474575037674571727281229334642039322712696009049995076570389668771312166527522540087530922507799349594671318366471701679072376702564367743606870273702885937004381827254892492338686445843242329837813797213439747735226159748922797440193919425692759318477252683968755098149542703807546853973794432022929338965357616471030123908564480943642570618869536607401848732726916486025660271128146549276834221002997905445908152739523926068718538718055428614715643342471747722732753467051050915380103878675362992357275021139636415907220239577257121708692205654609989743095718514712389401063875409081538460109545876008993912838858503926417621856015985018179748162166742579719605058332916828334499112637961990619951732301510096944240647048497682636122523047739718956927896767487476985787961399172918180805650573818085339463389382657484422886555823799620596572185719923119978217037823000339786398431830931670997107147862861198249652555453982917835755411730693012435296414311893435989237209377351149458788320879500173080495558916283832017123739408271715617118873325496617224835986992510794425887963204226308937382180415847937611777135695103447199142773599209014508539968479797098618653629334872602755816539918952898482902530010929223068402066224253599645847760539806372851523772224310371107262983642591734610097814966482102194557433822660350804915208466762240659570825304007527148500162600382207960375879735932983012884259262808860352351839318273610699433859955898961605965951678842765486322697615239620640989471837890150896114925940534398501107126622433169502640031894032035942738092995808289533805568465448595418978507816671961458030063237021360798791082895413601804149399300392703332195495867142302754018890524697919703442582636916295086704108953931293856286103730824410583511036604206844351136422225425812367947385807701691721843020814173355064109500300459285840177831261218343575897652248029160149216221118039396246594929431495020333701266488102966108834451562092135071304996988215260141842068090383610246342777369835992999960964244317701384881887806111736064764426058667084314916166133980583598185383693525766477690031673124516648526879451681420186399758220337669878546523619842929920887783564086154684676922166423487062863367961175968535632374604366865840503729690565155281704160667331886973801704108100052733058459282870583326199940626791162848542605183376396288406330326016132945088622338049837944459078987293145294339569353586712191621540131901274702138860813355781783517471781918666564908495831437991903038210157240670854964776465637665393131853160941705648066156263291308747010006506168738237867817480586965920972537565938667285172401014374871363586701046662280356669741057564124013439188166051698090097910268709142647729365422681588454776417943413068572797643163122638075585002476975239347473142415127012997796872079943763336597189199857446115368216665668926850089317544568633914884802862167367738777808587981818034153351034725982153068536393567152608126035449592334282187052358561078455581279824465943643524144268405044858415022240611481256933395069366190111657582394090233342939434564243705742795071676060250867656344302018779202386034507515301659322085035287197666606507249797666062491114657615498106883170287954027777498588976603591999052504031458043892825299422462696036701032984136591135454278405346005631340296439504309644528611479016466)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [174754202029591795231754493870240783760577189075078832035840,8153971047084771899872647209,8507248038050141200851736619,38803245693227757678420338630653635521321010,764388426029510095777751362243333531741329559302237020207930822642928556137,1051739150345126180395190,96069906937343759974831766381467940343147117207918697803508998408870085,37484279947431151083997409745246406,567244099596145945448374876422084809,124710595710038120651,567245862637950685594807562069448921,6155208559730273670599878962157263625114503860514682444009,19721992341941900602135886924655322919983420502490323221,37402942344762236603158800780400918,32453915548341664379815691530017118,1309861528508219086112880831505665932816460311950301147628149121,2592645885283025596789679687326294412154264068411579667731576445040171959714694757538073430672121529760646573459480091126,1834172783095,1845983222265,8369173125208409307160058363,43893491694595940378911130672798204,38687945808396337934290738552316942659000830,38687945808396337934290738552316942657985023]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 9523576566018843925968274771058157145039686137530923458254214293019366759666387551368899143109112626026843737503237865407726409903190183551891828138732074249202544487135125910051175270903153614734193918679284020393125134395990115570144781421142941999841347640966007030580954035504324381775068169490366454388542206076698690052048819840170453389477566683245692727491805964285576460096055154742764258347377287567006066723322160124817382427492319723932900685063338935822433972391508413325529977162378714539291323824226825943584603797067086245724912548866885533868038022946502377531143078152304921898903769902614273216701822436661571241284981938343901216786993932556418219535138534936449644800080384344192477480711167738756541633986198429966993287305265084965477236093356783003602151524115960550179007805272193793907317971283916328344807343872742494584770495664738787355450429044924864868228717726213449321550770128192613428225551803617199121986486144936253232671371923328702186099721547565977850639285566125155461769204457246087509272583143795886210169983747455766199866712308210856390959687099940783182574949234267776535775882150545024291083934820947345198284821643157161930589593721170942532528305527896829221313959563092301378614190186774292998001680077634691714640942514868904663849508269903889167551763157077082684677924760578976292846141994684182556127581650170230146012191083829879759493114457252094848145501599836225333855599251017810789773290241107408464839726884284887573148910577196683985215780199698120126678802465137442255650988458640774688081273611125176639118854378397153110097029386579417131644020269971111056182537221125402656391147074124266511518288163294349330050075465854239414139864198689581378728371262807234141205654231624008161826681883755967389899793074534035690625922528390040496589051195626119835346504301387333844923816440896219212992552183987958022043566194391870499175503369286789995460250526148042794209672072203857655073879044258266038772788685519522783743713704614493163375353305982139917335630984240557344604511660944907280106678111616428246918074689145584322616114082348701590229286228495684190483470003700512982560896719764517044143523555279748572212934289679691670411480855422643650332481778186252279792798588821269722402795144267217604134092595680275344532045252759070413542617537927400066877682422889412452756834329362898490129920866255716764656877472949968424392565304522508623950014270878378474214001185135136530900578362164499200417632133728690977721700749130472694149485141537737361886185139319742382468011840811501306944863977627485186666290103481026627570884395231399222925381314732719048032952817977698999246837807137680069163808312619696969208632868229305301419049069627507238686436342172947939756905030369360865385855711377421228209478509338965175609448676713586365)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [84776373169674659487593000168263226163538666199628,11391492407305896442882764830329341367921089474029659288993743870553,38067225435891838160488710591369944214870619,68560266232704719419555097451104,27585225986601521151303505958017633,568964640277831013816945857177066085,7871567611459873001557228242113806001822019005800850102945,2529138307647707766473007996164389587363111691721378,4677450348870318467740678905837886708389,308768000409546273543840592496211931698878585610,2579200715587405730527114056691923492225539925580559,3544854090903413208505926801012781010624640311760588649586196849008165899660687041205476118,2529435353573752194373253251931781263538371350862616,32453885830527166072562766548572953,316485093418338085545615196206823048358674813038522908658639702691854579980937013572614723720812550474115542876789530,4692071856823952525224060317288225381155,2510068968174556502761353917886132627807012,174774456758275559888266575691738933338500153136539726420774,10750195229504924530900638385899874640948468523,10125714474249002219938788087476767967359900460,225978901399467791160198382917081766702,4050791291088142380778796620591,4736716538915394298952778425544968346416,27098388734990814663153065205898034,38803245693227757678422257308210083428473656,233962301257902770176578692055997324089,2553625111140436626084665867637398958873402,6106141760005479448721825321333342406271422130378802830141,172915749722461803492651343182290389689465553017905680077694918504238245526818197465128089076480067834612975249058706570598367352246547291898975984467,364890610667323539171432352405479234389,227086119760382800187170048963764523268299775894005846200385408057075606592343,8315993670584956700441746265,29039444712680761042980340998273950263268134542475431814391825262141437721801837987306505345917,764496023188178430570789547692547706449096048450244191936319728341522160540,3442984005260258878372355751942158827137723992144951541105963521702748477411265659271224237,51814382490418397726361050759374325609362110840922221046165917293176350424671132595,4715995398492096716707829609356971988500407006143812298149500655229605954531629664727779740991537768269192147,1048517508949825746344916,11946120742308604891271849335754598779615315676280814054832474692128702246728442001923331474957353750803893535504675357411666506439330719771863960198177725439]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 80679901976263472005266838705795331926365611022770677988167002225350804524016215056511985559010553987156839649646584589117798020481059510449236571088018038212380901008220965092143772801736243172475695076861058511990971440948753107467099681951638207933037183056714520212623871348525871246430675279783421120411263705930113781935007227657818504083097387337553348291451906698017149005565124637077461139930603547595231914170901404675665147220081039274064053031899359063698053753063328714719750030009720674409935511038087330126372455874787017181639567428901747928900002840654204562353155219435402289917258193585700326065987287668541870024803710621310134148949799552596668493294060793819736995626420805099936196524899110324649446507007797992509640478248488702149225897903408597187249868102182424115230971290351727507459137897997590496884711711308827271807754726072795021717538814070771178844840996376807730890268007084585960099650335458865261645166501204029270208691946790024699937083586497454738696414331694860282349951269727856345533391531840612345321370704620825559513012948298258248272153089095913989178073891463058055583978380725070120776841914050811079240074082750949111850697796424791805146302573468591419612889246077809625415834184439302362051168702139675550756910813095328402654460297072507380326115274743300527787166783917335093647315033904480144113748576897794495363848121744775625837855879782205025254752078535145152976678231034137564323645486660521318884295230445743122981523197912693571042732465881073086814943743690268157172432733380544398735149090885184091164337996989012826497450646564236953402687772686415886049805070185256218650826153821883593518478148212740070354242282130549943701279191597306064752758478426463632541871969329823543843036648116446152754473241163091783022985926631274185258308922049785065177446664008994261107766580230190754577142767518394259145340136160169442039204993228889017662040669947657155834267430931350170380202909265112643495686224378362360922124565413649093071862232852282162831258686640731172972220056555778114888530592446245965170936990212048060127398753749470999571639410267065195754382262824256113505059321919341432640557650286678204832771898788505705470959049859417089946019006875198223944430892760764281543391516754523540798402699581721528081823171928540606159063120626468083703220419642801987522131051578387146813848816155817682685996777552581528152024227250828321536798827028207435007233396615337828983429364198433375019936965073777776797187715041188417843407853775783646720908410016540695335834752671973981859430569452527014577862391717672490442065138606230652012663209194776067107837133728585865963458379086399008332404278935078679068665754503200590836200409531314173875218465524586218935347149605569801472318087324800097346983893236863936823474091551539948617316196381836107477331104784221391290218204917539109704695720780309553186009336004131970966585741521633615882669991661028)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [570911811031784087796805531636145328,613662988083073577086339528817298108046023111469800689,266525142801093893509466749988326612362,38633434255168223333204980005715659679372098534577235974208529467378763125628022576169652109520495113098080919013,233962301564946960096539601573296217575,2308629782568803804637782431841925297610216,24665990914442893041162545829457291687306370537,38803229741518044597930287319503132826181098,38633434255168223333204980005715659679373534138265519952432173750740247675282617213556603266060377541680184794608,64551319513147369593760334847473,7880733741073656191928868338,985574056089770304439594279225908591336949,536106195751264281188677644730867193,359574915797101804759550279690024590842,21131254800539139761559893017150035591976391508776066559]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 443726013221430497805081625735187120623047785790938551640508778827212136466781803688322067760893657608696667598743318734687127423177665399983504962272450371135863589058366958964762948808591500257743828181729116139160871074026848021558541378613416335425300161432291605655490337209860246652938896088559609635834014134998887952960497765318125826780100234961909150800909733519217153927007250149567750345800029833555917497478783323742514269064988561144693624615681300801776654264240340822148850608157751144434107936436599763811364533868047070110159372068502020760965491105588510593547771827022256292871182413536999061759121168146627074239785904305943062143082253227370762094419068803268915209633445279032501695952655249428413568381241825199129724040402062364872742442292617150585524194943348966497646801055645576601455920246648049067779057023529388179342843922596451024843806148103411362210480351976429887684247416959604135870800978698516696698707591640937781909408917207653557719020594579588935680891261858094959081087405799125832540947499910404657960278616412662103676089502306598176558085439929957521425938580601061811362729312722694816854453052976897220571638334088280166819125490146510650767334697700757359080019618014145192484536871627915242847205835745375164003002049707030755738939161639634681886525945486973808286776281816078578319950085904072523411455039984839381516359340394148442980841974436734920507102771706332542136686032423779467032100365382044572351279846523509507085747232866283114141235491540613349962568810460912441055558725682628407726136465623566274132064399961170955571268735933061903799906660144196520700850657155596478702417978200856707475057820012800135996162166887356706821266417921474756138315393219472067202625957198721203093949436659742946650013759400313163754161020630410624130522008923582036318033114045124634193363361544882573915949493226411883378359029890702815832840149454693367682120221725037462175096298885670734510487052694583133700222346772406411051073287107781288500730512150100240717112669148356148238948460795794950512148210292559021087708103555454217237317548020309427291085557601363675178135965502093999103900799842303193950223398069165647019462510289493897466708519654751730553835808216390933390674572095402203687038970541366649800126103999619893694000650379139594176967275741837608679781398667182413771768784528768843941185155754582987498371426952531301410679762497534338329735075330600421577385645148911968646162455540941772269453707098757867187224809840110738137984570026047992689910633955214191708598070098206572516035141213943884576522897566160260891319041304588630250141419243547564365941021859712751581974306106106002660204223050735334561336755476639165325651807633941826202304410708466535167041425622317086068000913988388020877279695878080804643706279955889117146909471687995332429076357404732616129770520446652)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [313862054662939795986257278021062068255519809027,2463369306513232750105832442453505226757634267389446,2308595886605814757216916190020372488527367,281811021314186371730580589601824710152,34400759436557670040780546606636553,8151539913789796376506342923,36707063115356602951859854686460380541197836,36707063115356602951859854686460380541197837,366887292782708737477606301156369899023,2967429076082324603288062675563905038327312,302790669853554606822481183407379180788742462996,3021869602897763608088399082635996689440279,303082807224774321541270775560430263833,1369237236387061282,362231911494812392124038972763471191589,50021930196620957218560008891759213867010840393587260508085801,3971572804703540149990449225267,359574915797112685091926811352596946484,9144400001793235046122191244657970749312867896,12114042109961837258129615783604346960379420986090258177599,8615833542823565050775150145,302790409756201349773060059964313515115591867971,2529435344557651205417638598729455035971168517594694,4331966777151479587148907540714623180361,20721134342739961807856332660203071829789325905876852302,123125231877737225807,658573107011887293368511523666604914882548658544057937,2521395088601176248318687021396449200154801662074458,8369199392813455730207989340,8451637450077722649916710501,329668097495413062167505083074109415015,706465055102214951428311051627794108202675912525586027,69907498015659915682935819312752,69235817621356081910089396625012,70580937397474190655024633323130,6106099851810110820508804674604603281848791119935264530045,227086119949183062808325560196907311046901635624083460681573807446917047492227,8533844848983805534307720836,70580937397621764607614309736074,271177359656683338692977124710313369227,302790409756199321462746027604720534849541217935,171016477228976841759180617838366397257465014099602,2463369306545899857330242542199544106758859063926423,281811264752619217122040916552375869084,306806014093868873568729236397474122205207633570,233962301257902770029094813657891577508,285799435468286850366381116358019980978,32453915545923812704590622852652723,32453915510864815857366645963202228,46935259019867238655368986547285178687449297208255998694060967028088708793,80553924677041616943078183348073366783196692958853518541102779,15100468696083334808849116681779845868161427033088827632533957779674068986397387612088205046931476506058444,74910434220073885225934301346853932751276954033900,285804384960600707011213509676953444091,528804429267223776993679060678844199,308768962809821606156657475602095009107030417195,307072032952570814113705351774661451606,229486129876717718214785700502439764723223781621485122557159328018744018057308466546923723634614160,37971137020589743637643367998431121,126446509970,637617001167834145900159624583708732914246935519174557,8369199393371902084001931166,4686219485284753955132632212203263735114054393197024680793779920173583934708989399312110326643649513245748045703560158631866507263]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 7787644750242808166896097127146788151740426414974882814461386319274286150962259209725754439729272120701894938011056900163045701656361593770527480003119025947576905384822202239568958671321029965097850208951527726758174204758537021380869279066879449722442156674093524936010718137241715497126481764897419756821943169573772107188534363639961996801275675187560609684239337364340428939677181926021560561134932594902340573618407199987559704105646634632058224064937419629677040918334468046395163785537193032178374691018997248876192860112344577186470130997494192297933689087551891201037516116681996704656682700353687912799787854929303271471348072809315329627832958098850018595591889922775287243196573096574374742800994705542608048450053683587501348761725090494468630678033466724634902307462257411482148729385574714880025628179242427921748071738799092979982397619834327607731419201659221210646773858089227507967442192688483180375180784624651184843986094558734664839881533392696849502105079085862731517885171818514548153256728559059023519782527416729802940227141405930043553443156007139136447311169581127225569475680854024519116645489237411130697059989128351144641264087106037603358574961874515775286649018166441251888369603155180794955573422592531398605632701282767557264631981901116625549837470478944828479282773257179411182462179740591525538990254258178893711574957730633130445601666926507309616746188912310139378045925076326634758630926960969514917556559843152709857889125317742195414668233782262068318861537879728144360636910115904676366911862581464496261980089415286392700357662224249077138735589176128520277174213621913317658283276815629999715576885785508448502768116840400861662456501726804008472431935804697994230618635358571795852640804796390388993623411058051553929229957338479864650661825890643817120659532067817162428063291024280169596166233817587001332370051675230561021708458995795134939823804670087601788541435204691968814324059724766409755729470933873355159561178637203618397083184007456242781421294770207278038267495107439799755477754780149141479235799504520277719311705580699498077089166450806187501025585760239065942661523768543196011712467319469947565576190885214719919519945738092774247600215143510871105900676683958318370168632532358275600056665785506907552335298363645843617685859080643195037851149726172001069137651460471558517349417655317505914220112984341520024604190244252911776301752792174348312885464515916582312918316883116415717041124085405377476915520906606763255969641048865971818079745112579934270911020646163057881415500853525957933749050524900193478855101084588212185564715339194680393618369237595696548270172748005704983814439513826277791083605546101858421720476935309949660073587713363038424320307254165674283894774273037730502508616604193400762977993662926239306084600905677276667990470963674451802141635779365920183622502232023926741434423770893048018679688916793024510486287670969115900754139094496846453122889353299239921425849076062759793550817516445045986957383772430236935369540114192157124)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [985574056089770303230668459611279416631339,2967430406040942752696154964602677319802924,3410846320640411321415624369355987258137824787209221358820349718208562,80390663881311664796666471794736194827880965709879,1017796322570415821774185911929627829851608266529939512,364887933359519907732695522460077662265,90989004122527889765097938574527782651182913265722,120309333018770788673439553267944398950,2463369306513232750105832442453505226757634267390055,5387806432348279205700546338920,13364845814587690340936718302864637510997961252926511751278,578199712603116866558250497722917005,35977482434556397132400526019354019118555306,74910032724984567515392592784740554929069934616747,4736724327786591513478630894235364532405,362234426592839871549865009257445630256,8523184196511125708978075642267423482712643253907729131657531091741659242545267736077487201389868949040347766316966193,8615837084598515163938791730,4516285765982884989921915052340,367550121552175152984178522314863157558,2510084923373220425679951425082609582055735,8606913459678463977303734697516008373472075964356717678522123755645078846052850328447501799360667810981825803932770617,8663553843585781041171385817659964818316878089558011758107299427413682071099377568701409807102064877215485331668836668,559878120757253355600389289494290759,4453598765664889211439053914544022593875,4599141441807194467726730384687411339604,990375618839098591268904171906384888367437554724456243037032504502448195184576132663240028354515066915237690188121,8029427806362557395177259812154568596290028312986294284237547883922606855036126524596964369997618763152172965712470363,1053955363639951804414328190622665820372552032688502278576820285683768157912478812444689287638787525243718233858408,2480176932252463298390207553230790958544143329108332,4601143073355558255924246935057416069486,570896480361783624690214555511234929,2003697565037834008704012213307029197332851,8774371986013140517784410414047908794792317133568531635303445306096627532278495662719015341379036699486173276154208635,66682525770471857226590326988231165846024158814740092123829204968044025394354145316159698536844415539203268242629044838782,2504645057800341886315318076258040196669825,69909257002873047104041111495042,11196286375336947703620743047585561302916440465,30506011848043777960063386676634002,2618407977247029086731743784820436144296826418243172323783070835710570778707087021007785491556694699557204231436346818979913893733340635308451,169926009045197612477125176502555326071475082402314915165121062761070836488730247698296794120130743599998223520081386259272016292,32453915510862602248077800548442534,39144720667606709385138874615722957312859310433939963292741214503265812409884641150070232844592524067427981985538283709602557293863341,2308629783948037374292110761820629276828078,90988691901198763840966729332229237421823895904687,309095563882535851742742958338339126663949627198956396279240167095366786758238139738637377237010741904457359379505588,3367343201196612512266693288393,281815158975264327168581900466495168970,53800564449791727947428171033586769136849236187453279644623902707382153502167602387599853874455602148467352719594583511184005085450455163502477465947364204081238572598927871]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 45005133260705553437843086826005339191769907261486792392727901609824197573175817475312408455193515582421220952839068163008683241292493655425893631879933767030934410988671094212495461927460472647929481628058477763929631156248644746494940556006730775421088997053716795249319486578736639664668569158588078962869564638509854347501998942435344723086768035917506879515895120251022725101679793165631125959867390690917246054501096849022904996636609100762199241876301314034539607554971332037438850145428406227571970733162558078499577132352622111041899555887751520719583571177693536579314581590705089314648164557384039801090877196169917636476808431434288046716624483943137987729360876391688372503709307596582824571693395885544916518343740123463577797041661326438172491907939287629784326292441091908592916169460297322771121067582967694667599682519648213978491791477852728912103848422282156151259726170027462512224440470196922400556508295958875909629369623293287715489884431522605228751953017276695876335317407345365289389190348233709404968361535829947048460827894682987544602480003036525323660116091311982487578207099261426550862141312343263574590112902019334225107704473403679275987344616967745837158450341098430582856275689976151007747500108788192974827372743969319912775994331611624845876050167267743813779926496370448225928263337320346827661384187749447624520493779303033412081389093598167547705045152998900781268185613544929180867157011490103000936625781716349303273190236671076475319945301386104669720505962182480467591088509379060132703160265526054417908304278825178389661792284252295151207953547456037935900026886649788351386705841920679699150946361418960770380107349711272188946743358828229478598409395849103462951487358838043356547438489391270749097987104706659944657070582664869969404610813273627315273128820130697160613386298528237463863147843692650064082805637146826527391885484374843795485429563420500714696006292596032079064045789893094028106918127892141531965632247838176426077791591370835780491137824788827314174422639729166444299059204021823108411225920867175288582173871549314575869183212242072261413069892419930435881522221354860473838678417547875218651107649863079874816430051866631695534129988304659430292344649525652911377384113781932129027054231315775910418104190131834478324316103440066627104060383296453820597013477494975860536854505647733705714151964483835182307353154087646495917375588624977497021459367766342977804876434746292903653913774896466589517218850604916920788696150934104378951925654459002288635510686157069421507715982010566124325460440895298565917173832975019207753872535060389235601861736873821862051636230240888746546614568185344728746654679983994067945070263610621061833067837711550852091425451057605004455291754818732256727883541010733582077110134135632824137682984315859024779442702604125210123204403750494508108487569374010418976287797374576746944187109548653204524590082564512291509803543466885117795965510048429963157145483731644251572032567281285072788)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [320673551709034163283057660852002466306943471074836178201281022192855245442566335500260970795014621067835246741391947903877700216728691411,362233209648263652449639572422368469971,21238955092238545945795301991436266207633168942101076058292128509683803295568520283394161092543404178624509323352763376182266,39144720667606709385138874615722957312859310433939963292733072871991313614090452293057314338300609975460597832118157851335604484285439]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 419352550692464667810711325357389061220600840165055970285379838720470443247593008927916540024419646690390376412295202364054389911973160480797046117344404705788608236252401535844118761360073608979442742323125409545660180683436647158355792361737586743254119865891393188673423620102128368600115391920408300846520315266919827110687392120800412140026487064755655732022795923616781906449993258206562601286720820841992569997826475989858729205134697732625662351967466458083152761666252934180676421893541216540396570684620860291685712882638441432486606878344900510196010749953691700986923992739476038500478437098522970581711545075934879505873488263434609851849245991510397155958813629386271111227420017424031603366893468696111028339401184828262188440177564493094494087320346965819566852733934507763347313015899502612051717172587366547792274349408240107068585581729399355501139796395438889377245022184492047623435241969357287658216947240883260473610147295926208847040892942649525063720461300408793041466641802247895370791877034273678639058051946814887803826462589901043694104396950791163837834564507089389797680662645966478119230324371067107006077109206341641484790075709013328079012545530464339687653454147847816499264334497991840402952601157995925199491729899083201591429182680306132723891761331590438561546618360266624156928184219394967113418383854063606578980301713514628726131061861457543911176226323767238872622041540322660554626914143702859767819181954663354009613157893356729455953567113334373644087009426445317460903169147413321831481404086524786839071923587245987159434281041144848791935770468523189171837759655759646947052205311643399316225945020883737452033450714088889570235354841031311453250910266136161785132947422472408834746256852055771759491094993847260705399026044280604879085015986109500845629147582929540929980209411598809226846020332966215895618243273671827301319296640230513009196290582355906384315079063880378213057760111024945323879340539079207730366472883871503228809496465965235015983247472833044869718647916556726856947894449659267058296267260859719548512578917684781388165986914745412299410207509437235402943196194141270307326260076302782302416535639448276044660377784959000100774465713296693457623751531930650643510210110124432894653060475795108485800671148809431937231799109161249183922387761613811243819859924512439950027702333800112609115018646016167921099732786335686584760986536759363865798100861682480037119371750928902663692254826026737485006414949780403371541940114332598105169796077426709071612903814417706976468862247379072352902137902261794781605730342638235521111100239722384112884997677180186858692867930088525012021016453356821808261056970169544642204661069902081631043702423971024376040775267896837374804571971230837704486557039556402513116663560)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [745381921771748464978691547244665941583890739371451399,27098388734990814663153069501424648,218001829662727834747757170540064908297,367550365178822037176870511019734180875,24309140885626566414948164072607541318466512160,572763808951891156921604470799705398,71193745187807467962190923953196369903226296056182604564216430173977817212660089105681422817946360201103581051205617558842,294861819739838949280120990842162060450134336827,19781855449006860059432153504003561912835917044115154236,575849358923450520590523566881558651447918329639644585560472995088363387849399876408670737205733420988232691213307388241225021,24759369368467896853354535100701091661215960919196179861753476020225705269211306251838692896004172746383615581276603924637923155476849982,25168216150884175729288529742638094211789884184582796270661814257264814868775092583709675362030664752011544499680128649725536368892945727,24759369370500726861772880938263257666425131594087967105395949487332364988600342473912796186354542681398540539085208255331756647471228224,24577659689426825139135549986291256532836721253916137590325576937537205166571992993081248423676101790008349908683641710848372997064074561,24895651631306153153750879152242258516616439349216839241698728899678734855121604584536457008363373349941183511886383163694294385276593474,294861819739838462502290503202071885714492859715,25077361310347224867969864266652093644995679014496881513126627982367234957760917843293901480691444306316449184479345377483844543689368901,8774371986013140513955920617937640024672542822935243819861100295863383835816211876798712854020909869061453788328600903,70971833088608760804672317746182507553887051825107255775362333774923932268619878973283637115998350461880735247272511645000,4671455213351515185629630910174900469658329708802928322884062130766237776666960000940709349121009351561581268821727506526701200713,69610107143990903405333585015075757377850777755643563543894405561147215766936901587406481997279837872397784849137784694093,8029427806362557391348770016044797270986507529178870800057978834558399293283762901401878211724258649642165928821105999,4763388597519709256171990990233839554141787215963650068673623514860655974555821715840636215838898940841628586701034980976344802640,570911811031785120832593610996786516,1327537846995061403144770556893168546414431986597494825474172245,8316000163946783314423883094,281815159173340778526134768148231234911,27585315107403574456169878897960316,316485093418338085545615196206822684093416231195256717100716273396766827525144760943981780172835435737186388993484283,281815889340086509986270030249277531644,8523185098791835952829443009601334160848008597895701389792637861258773654249165301671714932196450398871532669258278397,8577362857311878361746326689739031629829993239392591378961066764689611521684973966262409548296917157877641782744950270,8153971047084771899872650751]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 677992166040874446903113271046773581939007221137923925940702687392185337329662297415113459679017370486313113299627794772968114775042470253371718355542108348438328843575951910458179320765200877878551937589207387334234410339238686456889675694949219676573525530529957092814779092252849769395815538361353330882927382638462862372069952632656832705319996691109096146547986452367869778026021227411143971360818241254583529722080531332361592886429328504504504247193871071034201458705023366985610676176592614101298599711676678309258558425688005050752592887825439869187652113577050589769962681275883021821874659355354204770235985772113682813665957910572488462251197039703234780295357711471099674705136802173806818488149742055541776270997051777211488197198944523951267939292775113895851500291563535416343157160652153112714040374203476665243693790672451073978943038877967683613479419290492290912860998164487159397171924950709453238515920913565311902203850958668471715538197486865088524354989795439926579777126579399406911290234840447470292172947834993976837295717950750860032811417729077577645496999864608599824655690729269423339498810582681485103161447733798779851998810853490973709022997132897754323784741317707655271487059317138152357566288259969570700352311530681952843056893762673191159773620135799211734599886694570995280541681444855142697503487756410477720749512199058568013062540937004114916007852714697892446040415148707027420230490106782735774666102179124269745380151881559783580691538082192443386201215201810409492942755695847064483160865563891551794779214038369317910100460966531295584210942527643006141349096877322224104851454411371984959684160525749169088478317324220018601311306883922038391758789684342703344137455235765215028031551861650212636368986184827928562706070098913794821776905987692077018646894499300569007180703095219292272340875133872163236067143271846937992154258620565827398613983851512134121822907305382695360896562507236929121969446921878540804936473280622449196000543735929381820455303108613214485253729796308327669584812814589015346940802281254235078440920652165312348630637530265501664120215788870851742244916870114583317553875032383396820884336581319623504133723478165257997047447942041466039591286999253148053171688497389147629378848490988277870549123331836146888900397163462845146695087715642807452108176599822619451035411659130017486103726533193006735869230923269229314204015983667161031699320589416891785077911062648407736026722399879907276940411683100959112846463110232169810748422101053137346493638974385766797670253300023744049952446487285754896340159170352333060347361454742796370169827836269290888702485336013919927843585317103776322315675140366277211548254763855848271343020188429780803461371659068963883032241371756698449693603117482852161163133536562064727382195646082616922562284999187228712811987714958019210363654855523526011389571488392769698729330473784781463039117177389080)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [165362955629878604002873106333424352562295722516100864386561,2463368503615610914025252852891290871146131002336774,4671455213361630419407861555385177729484038452159451138106736228590450885498918341583561457435560478253830569825663937524940252692,35536663516926800193920150494357014,4391781955832158745288043059783068132889,300738741176666288055924442641004359240850187802,1312281020086024711741026721550462616872476,30506011840787566585062228598957597,11107018054345552196965109353937325662500136480,362233209648263652449639572424784389665,9144340114755112942618933269879630462801356323,20652850137244412472544394849400897167550127369749636644,20652850136976803530162027312281346662580093836519908901,126764632968600561190,69017936546041208619382311560743,3347538578714851589891679168041,38509102827917263914561538961093961296928319357299179088997289696786534445987029758858741121400475645785174798947332911113773,2945651004599344926335928168654102345721390,34401264523347253393620483181913648,24621389435347596529836554104179475899935204916,199140794345482287699634967885259408577796373587511,32453915541088109462127916481750584,313496052594898312578330247807572825768317999473495191047251875147969435531013260310912078229318237737626664558953061487528503485900367421,330331980821413756529570886754030069310,294727525214185487720195168745343560327540876863,71879662700903372198596710837453284908455849501094498887661257594495900990961135161268007820014639491043846450216161093197,71879662700903225407960857724844029533023370737622373325894703216364100351599144297629219110791404747678048571587385468498,4823762508560814322499177916374481701349525561335748011632520169400416640875830616954247751359917900830162907935539603649884956249,20048242619462265095868817140880214923175812755938715227,575864912923264636495653336271952644422879839331456403817876654138849983322217357135267403043671287677044721901858972256806502,4762839590477086539975267318148224249449775384607906386477823194851378650755352099552051799130378784494626523535744904749528491625,2464382518668588766438062212812398433922353744422506,313496052594898973765441231112245969525243266505245475927942159843111901433584629800065660375741389686499433389101629917733820573337888365,2592645885433387408611872940411755611486139544374504138196902358442074845612826117338274168977772999368798156926815938171,20048215946388263435656073983938476744838397737595676289,69691375927707477293315879184006,21238955111941954098423771583736846685570612736859478945433983747266697975785471625789582245724200409398064030795447572473482,38803181887768465772504731703597296829769356,71887843543342032521951158961817123960513833267601213335125098729249395653383752061393351675391303349408318204404790568589,32454242364516315364894941655901843,319628754331143074211932339129870581396902622132879026537893504601725290915074355105558532770937963231941851076899790356267907658276775572,1369237236387063445,40242687682545539761317280946235030,362234426345247027546482342635132528280,2967427747260402916223941404964564476470938,367550121552175152984178522314863322779,4450267987646695043695810570435403294364,90989004122527889765137558700414012893125558773405,588838196845802529601936989955625540757379877812206308783135656585352389288709933693649323623427107180283696187698227804481184,329669233399483757972621903179025917603,2967430405716394486055687212578685037160101,1116246472833696930948837299834647030802086,10797845100376605115760221055555564323412695599218803364886644631208,10797845100376605116491685508957734624346905465936059520838721971883,4823762508560804470795064920716479414973567110423589999324601032173552370735054542307746654128833536137083723392755839962200516272,89161948669902673846062434583161526142198214665909,560974005893323295350210294188207332442888036407654246340181572017296828482851686781803283209574861686527440614907032243381942,21238955108246061974996394473162857307888497485515578785897213350896692182455906515614497902608844500197437861989078314100407,3022383956111803815106754681276935623065610385633903052317114054391734890447121424010562871695678174532033370746101570685837747791544,4580747757537991202111882463059470193423666030190520073043494028227271280715528528652920039890211321662538504253178084501252843193,575782341462191963074526845169483987446151965001433316501067299232473045329475958548154558909139431833933006228200682560792250,3072292010605978482579166136591511129727466252990667750670182686842798073987622685225282411005552686937786412543406834978759282632379,24759369368469136434195941810661510699318304423926984613434151366182036140778372076736687549397439313855172754430196307845428438009751228,25440780672496267894085932880556514950274843199571345294948048427913885473384682629854991659441592656568387618436070849658117127036577469,564775319799793295441864087451818141204264581744616941090772630464439337468175041099160117698855094587322787199973288998708926,70285930354271461512782595110873420641835505443610586885143054689616838386761621743813459492083623945468900132427527202496,3000202598558837296230127367803790953438118889030896519715750217746817919984676419026243076446845057907254241058410342111205954528961,21238955093470309651348463127853101969294455147515937900122509036431780985767302834126558236022362708759388854179267872925378,374358724513883893171387855007717890916424697917159386543116936727344831339723757232307792282719624382223831448455851723888633539,368943354017554176648773764804313430566298550659653939139810876550094411742121768261971587273342038566169889438600207197393757892,4595480546710978308548152076362810254898328120491776393129965506793931160434724665863947928101966617199045681908176765939573958342,560971746424679969305194345258931829810979382149797767448404469947038422714130638271530862838315987644932492451990434887083719,560908582164411219236296926084836488205438496658147087424591287103728051581363109035709561119515686197474456016931485263177416,2592645887687988288074752839185656984403903090655159385148889434321074178283746781448298274702924037818176111837473515209,4823762508560787231064189718379907399143648895652709192135538981001613031946863623658214247574271586087235259590290071792522471136,39516262470129968996877842172968201413784771753186750853525135989567152280111368490731925016239970032620309174000156013856921053406962,135573317367,3961619713264771834852264879864,233962301564917945138891001122389862138,21724295036169118325733387931580862561265330947244740483808557965943555151455989459483153480449891857447519996546019391745093652443487506045970176,4823762508560804470795064920716478747445023820224891834353454101644973919529707409730497876277283082647841743508382520354111858435,1370333333401369759691984165608221634406459185366935277902133560147442848157604977918029559995281624119775371312509658857591555907577718596528273692403470,570245997723573631058304554464709529987589075781607461289558365572049896827871851026868599271706816323334429827491111934994200,4671455213381805481500525659738443702114178785893894852133975116795570139707554021612608114501313187333715586577213189339895408417,2003697565037834015957714704934199782450978,69610107143991196979880861492261755845820555852679900139746742664403266622608616593114615746760984831320783726018427987748,570245997723576637192810504971241228522752966133002502163450132704668854562188208347567960503291880533851554098259963544708908,362233777308130038105880238570134939438,1245301710112452441936428679915330575607227070869677871,35981706056431666090245471240706087855433520,294727530658701816853314156427919849426086111026,36654980391656449382890054038061219374355331517794256862428305488454075994517371340370977479988510929903686006660303953586652253890355,95651750239144212865320483836827276805401130291420941000956620272765003374218770642976154996220207178931870176905802545702891523755428914998,24309140885626566414948165253271219629915744055,4209276636240164724941923821369,37971087513869094894774399753922362,560908582164411219236296924717537742021277006012321188594202786387773960994909476771960948087647930348604138807922618984933181,8342596532014333951138768702,285799435468286849776157372389445281600,588838196849496918786504754236962176475908596783308745734516381741350207494231611444813839210147124317488331153424886234457921,20048219235257563831866067687588548900060335718323562307,27585315118283906832701541470316358,233962301564954213651349196349211912015,30506011840789780194377462024153021,316485093418338085545147916445166131297017073480347290544128146558002449568765358239618840168788529433356233347278791,362234426345247027546734564008159651784,69691372300930018442830211557321,587020292931629195391215355912572793658398734963221138102798095884756901514809608747882136718199655886859181103394931261679562,173989520327447048389386343510241296645195479250481079423400011919638343488956101502121105359165431605526042295040136087389448139,71879662700903225407960857925125415678169877959435695862207768323391014888230344342516886705074043780091004384603883546572,588838196849496768039420998011793828807589895188308393474810670660244633503784317461039843710213791792605573159903167160362957,8589247504806682855256205262,2891189866961377399009338745018427251697615,587020292932860959005028575963936268441802806447339136196517912959195208042206916056437183239855696008892020334083163514054608,173989602989729745947127397849936296029693595067192798922719090266036725724898292658900569115387499938598461753119696779229636561,69691377136633296910143003404242,69691375925493147428529279969235,21238955092238545688883138040639556945255573616433209115175323547367002449375457948631377786078586802144932059449102218405844,173989768263812554190131352266060630272183105161016948994596999984732054653411778409492028425667924719754301271775832011335378901,38313243082525767351178093281168873294505942,21238985383766180546098026671085557818371546114045187813108536720478122681128699595724322320910595305927423467162330256746455,37901413880889346502770309109060117315381570789393362939327913262340078642571281120651388102821234198313965195523090470868866356586456,570911791224741243513593725497485274,373681803201842678606061111652437888645702978764811503859845130204596549322570538913650693276041504709849493450083402204137498590,4762839590477077920184781203591607220113063120070691376810796399864247092211477842364375380342916734048680287052959114176583804897,21238955102089498506809755455539141991200870667379847061925143584298206100045125966268127862884232119733526712859734631884772,1785870989814090243561679597899646721173477,32453598578868994207128212440459240,1425322150109286239911947551690949634596959466127005928324995006916657539313120666409911311237519352587209748771160324374542998939630,1425322150109286239911947551690949634596959466127005794928888377442662852424749747230455079685617217289693322553403403028190948599804,202808018203258956394637779867884751369308900435967]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 856135757956168947699729168012679157282559529407840213510839106547835429445902995300308499504842864635006423821161405808586523856991906285816127613945212197444689050099582677291240013060583794950168725978348850883262538556444488752411306625603900196803634771792935145323631801326601344838196661035737937943769610194874243443524870112510187990997174286981971766967180225561321731160315850136894738514118675032754928554891474000637082290551379236458117868643858583062079664489616765977993476703900739928840484684635475669133359080979703649930221050979796372820125671020783551845856517752434210588413267270886022742650761129400382129722725087896255101059535773131597800249890540412957241784205080802959316683429243497895802204326776457965515853978662530996789756116497326576235845542891062827967494775540582902464456429631281514477237777270895418079755133882775987713263494468873572490218929897116053813705617771819216934632454545500239659158701531621405350134583427618167196003085037445508812484010466585724341806513778262335852681106418795798774857157158917145021611579061433751124300807757021637636885077840159923367008137073138709232719906693432645919175811739829987966105649555686958254465391420515835825921191214537854625738324342308334906122852679138403036065629958954472719141445561451698645581737234352435823677145456013123382428215252424797846961536428564761392513453784376735759803490663369730781162971123723794842309849192439287120452150674263760303539206605220700839562850831337200543455889513169960836532441632097796933085283856240721701678324211156105796817761278412207488118125149573913644793189734115332318919470836436492433099062686811042630763808454161166656072787931656178340829374100406397268775792859264559968785277106575546283473240034890387737154918835319167051373543489537233767940544250982517661667604617593382006898272806618353030803102647792211902948204647340547661845255442328897130263482673421527389306381049552331829981310583980052185141205635194548921723075705519254793697684066366042403669879504821286899482535670242939207812264779868136158876817583746825904929608291653963449115063341405434368846175117700825814299745858949650915288542879415474587996482144669297188629300404653576554718069378253847221956084586443824472115987579099946760941132641192065450075783125993663197153539971981957267936846477658642227033792877512239056627272310833654316530173492517036661806041248429082330589526713464636180528740609231666369690660706365819602969739396739733415469133570271321779441122203590189585200583881010318732050051449218815934024433416863269316587413789629676434197446114452579291101326855616190431487699113569286291372921787118230939203417704644785627384931340124245306219214769326574457633543880004754092730186399992465321427348322883178464268057444815472598708878848387677922967158227235943083127065622806789538961863369350784911525666337208791668840109096379071065147738157046124550938916630959170923568653997246491727938065439350169986270004804905274629263314530904125101634146871790386293816030389640432670878338283609050370895657993777292527537121904950904193436567473297282290060896183800926627472530803816579701343728034147469132978996851126704817694521316997992317333858902821060027289937326239611598808024154443049581328801599762472953848410665587891589023188644298786779974826877283580626183836276527843880784831739877)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [68470285908741603910680776943058802917697453292823102168206909522858706305179567184186078026692898073890242160115258075180,729796293700535013267010174806872376679093463067960177438193539372942469253,2592645887687988288074752839185656984403903090655159385148884814374196933686704598307282793860441786484568986308072024369,66664728376798316869804578686695820426663235182734067070424271835849090428745657105490176515675827617339206670487012878708,282481315050366579548214552828568021369,1327340829335408821950639893583950637168317409481095808576235915,21238955111940000055908375258608902016236774118647067670910061513670046631227797253678211291419414196542390749564559125752315,366887779639786735757880939407927454207]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 35381545616559265235795969769109191836342309764500674462809361260425849561071364157142026521246716334960589263489123140027144578249999249231884961002149582883582888608345143331210629514713064127173637297795617312513982179299611358086237939953504273600667257618260566717628461763630700013723869812436805019284688898347273082604376374277768223614864842749956033001394456459102374136244210305381339623756809176012242650594131599201147145075197806939761682549976636098436419041526038672811173481027081735733280349450593864603563665382142676981759287930026671597723372348486279641146854121626636413157314216153611182143338287581640267420226207075577822572992766562461020767402586393309309197202204067233513969815126911362081008211513038261107501342263901387469110122185809520651288241789145074439969296981322606180624628186817856616807536639954946026184950454181366782646407207132659297827036725307139536555413239373223072801185515569666366890061079803392870700785274838133912107816732554711701576085012772182574976251236828871952481600697243396445513304425498169799769414486274941493588321080242475892781105252786818208349807521036791392594392749996338890862486639983212780161348580187394277531950850111965764583621057337789389685570386196502871717942722731731416880469979251951336068534254770804940755562643635938945172252381076369421888834277821251956775684327304241545335597317933161809773813700306107852623736265795863405050059105382768428478713329695002937517308841750865556870345805874483542749513526033632811844369345566617885321646227853316761979613900762815216139833876409387908147815253606801253368377859934808056860496037382046098144599205397224747103418831150527196502805788472438524874346380565141305769963192283581310617374217355910866608601606274814818753249056835875748876480059359690963621614910449794834553933065495402484669196276052509443684746008237752527147883719832037871478664741312950140655182693784763065993042834430196824231612402455411787705737989495100263404014040991975809833216774498345518185347076210193216952268205122783448116337431957008236701285715421115508252270823290087133527844250651752850079334198526280323715850883632090931588596950916775939777929453365142458760160989734342111316107059981127315426912487368811549977428266662353409499527991724041978627310498532987888348475093860974100452907854274022842211782992700719264991887459204835828060871268964583548533917285259023213398446827968414222345037086379383645227510939119364362607034367263639053441950419861306870536398165644811553583953998532408884891084016268530538069612806438091414249446493890040946961432255840593803710715500244406093074098562490034666812993111547553757126600587463083593538343629351345244163330185270854025269683688940211928337069094979147949695167098175292250610330421672416686768297)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [316485093711912632821625102439655393603992076495991135882432032136780662440483195933781971019304995909547174949661341,265862475865004575340956739614386956958,2308629782974451996710815840283462231927455,546034822866630625759878830286800365105638432008110525528046404917584391749214009091785593960018055645192129804535460052183717,32453885830527166613062892896103320,8774372888293850757807721890239749698855391935744918612300808231710840130542460019319480879571341736081674922696485787,271180036964455537027206124799605353373,382976881155464013067670068912289446304816212987980517236195120775384072018913446919848863101319858203638367885831070,395290008091837287821507268943584325618903631510000969319928962464210860072506325235915821305971394341390439132801951,405140509640935907624577028968620229070173566327617330986916035815272290515380627888769387869692623251592096130378656,412528385802759872476879348987397156658626017440829602237156340828568363347536354878409562792483544934243338878561185,419916261964583837329181669006174084247078468554041873487396645841864436179692081868049737715274466616894581626743714,434692014288231767033786309043727939423983370780466415987877255868456581844003535847330087560856309982197067123108771,454393017386429006639925829093799746326523240415699139321851402570579442729752141153037220688298767802600381118262180,464243518935527626442995589118835649777793175233315500988838475921640873172626443805890787252019996712802038115838885,45037030519720968829196016211464021444825938199209369410488098681727931144189073614266411629350621391852149090527953914276776,4565696008981164867673774580243812316587218658666172717015633735709889506000879167574990197624288918416191331311792299160436321193,4722653366777495269352516043917138963373,285803329829580036330057194135986023344,368880972378460000182699468181652745138,313862054662939795986257278021062068255519321011,37970938950183015200887424464595893,69610107143991050195969438127685012753283256519115689159587435894411347416922895830050546083733268350133384677974488492982,21238955092238545688869697384335010824042349943170878771513840176183479261935254070197075504537075208521814466355541739416504,575864973458293750283901785089519782361294405938198892527369647464501303787696854787082068792029460455056079400472662090296260,68470285908741603910680776943058802917697527399760214050571980608289111865440593276976264036653883326744007224518227635143,4594963105090856707983744427445959546909030562547248654773400447327486680476310750073737331576137043483682125951350764912704072676,996467079677526580929101913581822694665192,575864973458292547830099404886907102947228849797640876177796766618058899095540762235713131589811858463478744108972295298591722,4717485862570316544307888198138094864612515931581900219284719968742567569450078355641992782865906550118291323691225021106874330093,4594963105090856707983744407286616362462640140703726049359839782828772860596520752908149218998104061946282422213880263800007011317,2526402278478284951541639963578904367080020035053789955335714860324578367413169294147421351167107227293419759745385801364356982673858944412671]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1489645993846611112898877077753273252236800969398573057426553260284978497625832897936520647044396111681398274196919808753155409040547448437028220788182023328752093419616453788963274919193689975997238111964680515791353445438033450045605222243629449048786787924335811152109898454453932670196368305827076508489432283431264109883934317529875052752609405409120150367340425293102654680276821701476441263317595989440479414669917858748761422573929998356342292468002642680672465032399966291261522613774478004447299222491918461356515431236929883049110370052014413015397965424599031879668940137203129509028291487501607252652315526372698113437108905735206875780533103077929839116891698044839641729542765043902228645278017477387561979735440887648573218523117495466247749901983264521184620322849874747405411693133177509249103539340690298055962007383722509842177982086216415972821462081987108741238675757983556064115886053076575340191476845797209847036294883381413145421691067587522097932442555358864385899605153893132525552740082622297160451157972241200620230906499566629496282479044467797962620117127984787644730935662408900594371499378825336484564412905804092730162500931347085118917585623798920564137291783752731549716433274344410250660058612623613269936295298450593324030971068548192815059726041219299290319685909005646720458705986262505511600871379857448276147601949096324986032931634328995817809187210849232591207602736009666904180833459149830130214410929190977985321226209243733143881638934351180017418860747662539277214588400941525890222111273292521926057472475108059360703931817374887072660218982928430985882226939767230958061523131809384594270616625001934925678803932516995436319253627852653909723853580518274211173398296383727931632989924649825508721467688176703872212377999228208933773939002077085886959996963870831273552687128708384681477997929094569606204882015819693758157189040470016990638529008734807832177309529674954230605263435705954147544503082363727932750241378497134414476005783486992131489229881028101896619310848744328434127213504255808728836848833637924804398281960272273343167253381963957457690168948418546517641826897128294584271321208837949058182472253451249978848101207435488722316453004744704147394649769125813609928557584670555773638253288508854044348203107748473513400091538938918715846359664063528708309863071575291042340944525572255053009139349785561908446307566566225615438252907924267644438561929618247162483535479041892984826051641303849464486220487134382381365241550670754740519783895429316673771935710317546248377459281037390189637515201103902767355232664308168815538711991816452772497414936898462486096293130247118070851093723278713231443134189162924074902157096669128459372881318302367701195463112478409998161341423298565579498277018464698127484532898124183921696268837521976513482119114035607928481256291670846533387209938369767166994625627761280790936576563271808625054619231639986893437314604)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [8412366956364476480044908209319680247021221831197517321039033286059332561766829396827112308354586573631764028035542056,1400966981459696619923146606018695069179750586423291199,24309097326824901134495244913991593285987773760,3039019974359402807226503953547476147377692605972035913130574574268894204337148660769614908946721774123893002908429499609244147756356,581401317196908925803806299266553615736457900399254318127024903693247893140366883045725384691643073580415949539693793095298373,69610107143990921760046942683680362547313119602247004551948042470668418111947890162369485128584016429094410510936041434438,11676239042864283797030034108305358617224691643033406806301602048552727927081746938824200738762636515199448619267268744286380700752522567,11676239042864283797030034108305358617224691643033406806301602048663223268497063836022643500096786471515350455683051280600183847358934345,1425322148787144018192142835486493971829185991580801428320105057057258576531576841404896966027821555255880814030074388295944377576778,173989520115618166283220560972472408670554930613024209032269474482904648773815191696453601399444300819391650146859970982880324939,173989520115618166283220560972472408670554930613024209030944325697763299182212140957140122074651979959653313166331754986562760012,1425322148787144018192142835486493971829185991581712084007916760945710747885370202609044242598895005101471356245932491693374488816973,2592645885283025596785851731486207375981732168985766162752322089817173539594954207162803744613074396478383449360094571854,21238955092238545688869697384335010824042349928347681545603326353167796889401972134256273927735964604027202775590599598910799,581483949193010863374993065207798336199835845743395282891289162224333753013205501226596177080767040376260604702685360635882832,71666098902970273491564255593893540737922295764921851417639552721043651792684208634374965038475374765410768703732341386577,4565710717476470450705101260358322420380462837263366167632378144131639778133129203812679613061551612038384687559314790601772346706,546263715117121906719901433453178893462512162338139912641624371254406416057773717977141681442161169517733618231391114961726803,546098430951097172016190097939302169429024792966572335858494515066061591636155093134113551095446918195444912335391328085060948,368943354017554176648773764804313196918267588274346112838500515560688248927611623185098257372885132856055701083295511471393451349,3022383956111803815106754681276934529473630943189858775782105555631056734104341364093700089814113170607098557254354232054978871143766,564709653984955148680270442933713690054225246420817075065451075778009950219942426404970637602435207418499022102276845445688663,568345461813301515974508218239667811566874482352215082164308119144452514562729054268873242627201318097607758905940575789362520,1425322148787144018192142835486493971829185993571308682831834346987547475545063591914939237198152470834450363058356647415894769773913,375035645825925107736714616283143214821326165832544928555427838857937172699645468548223201136297548921211101693318126741525474650,3072292010605978482579166136591510036135486810546623474135174188082119917644842625308419629123987683012851599051659496347900405984603,368943354017562796739891684669338548029431078207226392743656470669581859473222103179332852889259236270123322297572393276753947997,379097173698181015219793103800721911201195374137557752271868676164996732426611845451207759161613263045382323314276752060307320159,368943354047845704283759435780525139502416945880136454822789151376578853447261175721918679871880308564642124994438260209429359969,366235668799680846022452390678822909323279800298714758948599229911134887326357244449418704865919234757906391389983764533815127395,68034393828220108870673939560903247522725330839009711561441007797059283728786814265139943197237863718032573848137517608292,568345461813301515974521656708120878392137827005898492829976849018641125993132696910135496947684271015171696416237300058533221,366235668769389318387466719702610966739130442692924416964310594095244282806707691912598282366924059049319967478841015795779218790,173989520115618166283220560972472408670554930613024195461006647569400662818699081835365646689767389468828789766567434535800253799,581483949194242626988806285259161810983239917227513280985008979298772059540602808535151223602423080498293443933373592888257896,45698086488511217428147931519496792484654342882173650629772747477002336935425384960091600839790336676699740302552977272581481,173989520115618166283220560972472408670554930734455838896241378738107013708376332191853193374970932504651847994142237216299134314,45037030519720968829196016211464029592969843537153714484270852319240575350062648278011414173912418809377348143874778647866731,13612335871983717519485781692208816703653788975799721765731548850513844863804552015155439291100363673946482688650884864159881835235810772544328412525,173989520115618166283220560972472408670554930613024195461006647589149128085265430079700058670807666157356046098279114383479123310,581483949193011013938596932153760962939288875714228680218593938737924624861205969971344093657285274636354243953919842943348079,21238955092238545688869697384335010824042349928331396405698406390431175528732021370382012951681767051587840908823262484606320,38268561107775733452260611864295655364472635779724230833662269336202995173442036587875753683569469090161813009258125233912781704637809,4565178567361043267109366911167344850920652317195218193385752881364016962284151649173164072087506012873230448669848759056686230898,11676239042864283797030034559592539093644368712789708383911234672558071073155849336592332053515071013044159229867807370123896054207327603,11676239042864283797030034108305358617224691651188015913712876334514230243691907015413388074275719869639370481328324094086794753836428660,173989520115618166283220560972472408670554930612890799355481547387863217679874956481043624653687387297268609430279502814020480373,1425322148787144018192142835486493971829185993571308571661477133779211036231680193238393156878617475734619848244014969361788662033782,557335938596333602010958811064751589088939216975035500889406608084148265821728188964708235876254769716911783803777606163213688,4912437461100192498391180553593,1683020406658581062748075329400621140323901732007114415069485544524342503763843261417726542127954653610470612775291830084885814160676554805456253,1425322148787144018192142835486493971829185991581894209216566456982903209191161930987172067080468528248991606320905226922123476446593,2559972551466951414446214439665425838917530707476656880415723370043800527660327970323669271771506070641803785275836763404671983620593970949507,10937175328140592308381696100694708484159789733618107493769,1425322827691866094806383929313373585197981113596403797435570958000676132270394221312351608484308661768212300920811432011356367334798,20629168781832218704435478770671364246788264492681334702514669030970917540060743696324515516150204979938316974267121381410389339249487086711057854,1840143367742749515716503926643101213657779581154490154953768283653254388671712314935510551258035607723268609976452374701890413165583376548581039168231148853143563991114723182374891456114568703]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1621748572067254600245844697544541519779954411116833096080068366164801314510411519918979792082060045642906154075578343020831181623118946455447544421438096990093960159226320563058593623770339534543526733562761353295082834259932685597315276442915669639594777206623343282535961919109441345314909388091574057030729775315291713191447204624986988630685511486676204599832041456292243418899387118122197308353518711831225818530263267691330723416644365123201313605773547829352868656892151503403244180155583534879499187820413482361841882770325636432323248277654839479144717254729330361543652021362827959219449818799533955427536522609079229221007694652243786345896035338169214329106802268361749409305479538400299579254826777520333705875888010493908033154444651855285696114158167516820118948921011275308980652348762893607611818307148879259399847206444762451365942241458022588763314957454744469635836434202742074978656083159895691870604629566491846857630407843365061723073171686025554043326325413953758925621115528744672901968309588526084712908265583003534289592769469717552710043721754934400464597858642001971808517436452628588061536045300686127385862444610417575934380767000023919855322287071921754417400661752896963702079779430704489134087864968272118729849634577053979122762723302858263389274315200646080142305650548057332629282470855552034018038896527572111044311034816066848615107917899708186037007597016954318926262461174968754437537058887903049170530061398454083256287317954657989797859676480533535597892810223187276644257772664619533468895132091879314997601287040410294914639467576809703257247151056654149112539118310505651427760712835209424742933509477913233214576892858310092484114284235316226705399867836848526643234852237400621233240134733514344920799789814168081471465076112638640837551488558974749892723653621974582765542838031322049186208557302699589626843678234340773907534090366076325961398124392621302078350507385338784781120952480107147167587189884942110857730049921908560706296878353053109592876386896426902142613372962197653267273740337926679781042504289725828467645504788184336253505546891191673206826149271185658929002050364419195505087956520750447338008977447250076419019401192528044527886975487723390271631657252985875628255688093639268043413831491547141459915851641286382553385239070903806222922110327995844633677704578422992575039351712866261293610385280674499392341898953903286545516365764101203932296092985057581843653236667194878359355967061527351199240479499488895851763069917016930033115496075496486709107717124054919981521289820825019443969015315862621957188761133808915104078927320527007958176034522463162934306495480872590422474818481367364980496370110645394223782275942970354625869037425669998878149574959529241665352057231298526322248718863124724941587035015528970386551305798619452600921395917278942914595061832337806050321344504907319055782262037950177495391216097541498514334449264324891459679873638581473949432547002585579920546627037572691848885481987005912811947301441505204)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [173989520115618166283220565456883741251474270065921700621143324937355551818658293030474536351024311036925112574279280327791849036,84776730019711454914702050021462900280271222091703,10348721924240466487393379394338322920508764090,709462595451127712726360640990692512946104302140927932,1689066588420439982517351538336630032735247332610124972628396796169999295789314271777040852627505387242495791510513268757097823053578933687660481,265862232723678545942227750459126427587,21238955092238545688869697384335010824042349928347680109986143287319416493513221814251205830511274465710468673362530381443019,2967419107278430314271948193896984103464908,1425322148787144018192142835486493971829185991581894216630878891613471242142079187348256045021456444407813482086344450478181407895517,13611607258516457530919088777645420845837211597468869507766071465766907039402890090857279702648631984347367546111704867661398624589441663785467228132,2592645885283025596785851731486207375981732168985766162752321286299108559636754739025113988016425838553462650703953637349,8416060894445388462471059369329068710815448056754123456664153438565980598182907260321932395815982034473089649409634279,21238955118096563524095012635527502031884213775690776821532785926888672836377098006672772656245605460775784794561862583824361,21238955118097766032983921334022522067427079806054427988136398913443595046266643406046063251750319705734511263610927417765867,316485093418338085545147916447652747479066006691124201784862250758504730322752096826821160053254326918418900224946161,553471702515520922498087877502202487435435196885469549434149008780626740156198237636215248487792425066266982740388204584742898,557272774336064851942061390797030885094378863899338900333850704785135423124591706878475997792507209236310047405728528406261747,2592645885283025596791046719029280810545998579843491539842414848803056323459233802754584308425337444229229900641614278644,2592645885283025599032158492910074403556173674303884331317407282135547310374695666818951656101949891214367426743487279093,67562463685976675109629867859151500520952047036202546940372708182990046677655331820961532197216159484630353754343438659574,68258460723429787190435564823480430849881322379709516861397101278190304556073927992234680728312506267994327597085167300599,2592645885283025612470626945976899666900827357714550000047281470746977714017336929073272139054867455151877723467756449784,151845378389497961291988579901821765549604326398814162842355885984922120977672063216170297614689814079501167828699107778926691808547914756090,11676239057080953683798173036925637688723039394001249502698809548548124666214400132326289547638442418420439253385323348233904969985667067,8083606467163310044117454968484106969335087756659571250403339712967657320735899545788124524290390558753783725741420540,21238955092238545688869697658342105934856795136807633525186046619896583101817808716888314497926967930441292694476318117572607]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2326165744384434587599822910211284152068061944795597375939823673964623102968824686951395894322584467795396642868744709773329590384875591455753180087327307067673930761303994962678895228725323723481164119057142932657444194630788190871102136962702792325946020325815464142815578643584164307983636816888038714225657170473356556683805951995818219089120569604315238730675690588819097013451566700917605364418734579508109665256661655899568425286033029634712773923807329963140421443583664007699945262381482061167423835980877308545956309298006338482331510128945087736541397638564148348845870349750596983245197431123606394877592033484139933081091685785771195858072687381686367653512986780968560829683846362282314958269622225179336071044766266288776427019071313489046288902991951448165898659277374783489827976554893776917538234214032122795788033252553679906413586312669048038714419154126397197219570322393938880890983818219903476472563971162411189040518296857999347238506104096920306037830097614638284000677073089590728477281506562931854026981662447832977691239551428179315892704748787853908683647558530587216539033344730925539061045210475579498938732707173214151642470403239021369954102548797826321547078606843099256541627180012614332345652943260780548768817303033868970387795342055063725999714644894942829103411716451769389737598543839052927532325405360416198620387795631753749534252809029949560383542945781627796531407317424149250644086296218003690177676254580259724147541747887962596210467192174599150802217527690585424146770299618469373969150669323286562668488151594920791938746568446289708173632628015393070757840101299069338936792264553461926859503152821678436455908851869836058710526103825528596512966271966985683330423881270175780381778574250169717791211842895262842292695607467911507253163028055226511512330844010569072417867907632727222244173842263930062091388897384258725346439318296208499151587903770724065783345315251106162310211580956345912000271540961296953952787362764291654618325027198680341891762772244592598467576528007655756701521231233491351280330510045963570145323371020877906957911708361357986804313190292764298851016035673389326550261400917339247675427137647347268478810644486828641974567353093473795803912451520903297377736882402995384678779809739038417942837415326452318688097012021684397999248474874108246277364525404834234407767392092711425641132766367334787730228137978564270896237113836732381994990249880625392927814132146983419631461960255205465256738085055946366740527651374751821885169968093159255585173930212628686165021166498341895109442121040602165591387876775483462980302078043280767385098024624520161887837974740355943279948357448733877720664836199257788080293160969837707065800646790518804095062667090615898780524463996895269673147977914989451194793451114804095909404496582408418482353305881870990667010381687413937217901898469674426024971166376224370412654988644554362591135694035881588407378518644911897011984609755420576)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2592645885283025596785851764934339103376073625098588076804937130491443596563344075582047140802827621240472437397844504576,316485093418338085545147916441684868642148566985259614807100400677299256513183924217535592330536412954268499718549864,316485093418338085545147916441187423885183304278401988993064800799482769775429229480961104736013649504647976860103027,316485093418338085545147916441187423944468853967907881049933145123930978596303461629769073524215932516699499235750260,173989520115618166283220565456883273996153065793278333761011135097783790615521005065529851549728272994577875561897006625061974527]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 37418975412083210269608623961752729166543787261866221155992699727073036841275295382454664306027245407576844849088315870189371292047390144524919600833621204127679334969486517425039509823821885056770567171975749409491239060408402452522410644578377465965754219090733658331497004116614925469348998119876524904476512372531587244616608538594978397587397447850913338378985202443444253712767140517461869061289265982129880130417151840130968979800836050261519646725851508042850259083542539483896575404181786043590047053497397540453429606180284897242115650474626515599002987675495361709962710342196489617509316853107995804604214207394463389606378146962164934155971636869925347459947344747843052394758447180102406374472155725510973256452057849161750572192734312509006366539295373690044321860440049367817856795885113317746656652415443917507516620678223746400204102920407766917660642470019593304313856508833316185861945031348173189417692479353955380498127385597331127851475707180940473297007912989646956661472422057676581634876712452308207674877800770799164114002025347215035825962498612857128550971018878762519213896809294723758381295702761479120513170839749855405697838666975503940572059393713078486383269685164924886233854619467981143088500909634206915623623648619007570547277126900024244316604982324184018984366221412066539066507856333907487267880051992750488801838230413522235720382147784259190318799082694275689480471880907550519210466819590356053847965470772942554125308808630619247198594476893511921820544603179454789349391925990315967649653760403592118595688925544234455889301294960137176170481745057504671402672242073168584626715326236095854477871978419659148583258196038387787026623343041849812052094974289000237483016965412079553476474264384652875718774025208149874837740702823774368193712723866600973724775413336114509468011371905398208603621409754512900653637714263172569772544319084627507452059459834355097371068441950668185391218949861723938460690877882404880531429047228855374602222744332916252152209999622438162920395068547456290909444092622023648201401777213742574218699885695274166723778593737069130210274255633447212451393960052981015904497264747293358992548246628610029543354974116691126119626122118572236893335112418137981612803148110633888488950535485533408128862408349808786465699799744895323067081578386750041878669098120104558694593666260941455290337227830911382984636770439449736703665033759428553337313444251642623769604292872404647190104145327628280901020700927236513379582485680524070279226956822335311077441425914435630135888910892217085603074065936569144513600935406971545545437621415568491960675522687741029047704247914162198852734129819329449676400170805231855501571061406789501725244447172696294193888140844627774689763168682175871419318622843475796721804724490226126439824106555031350035281346804088984315638258959572334652325287615238244720)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [38633434255168223333147939018699636697496953144457432072644252870963552174931290166462936657084319548952105038368]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 33 s17 12800 (Replay.Compact.unpack 33 12800 3407252238653261864935248051497074746615258712370310030718496060424981806732567146984817689647102786427271373991564097268751314643052594404439984457635379190319056700683114543867681704304)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 235202681505938093380504814702349500656173123482932513487575700419118968603240 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))) 12832
  rw [show get s18 12832 = 235202681505938093380504814702349500656173123482932513487575700419118968603240 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 235202681505938093380504814702349500656173123482932513487575700419118968603240)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b24 : f 24 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 235202681505938093380504814702349500656173123482932513487575700419118968603240 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (235202681505938093380504814702349500656173123482932513487575700419118968603240 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=40 ∨ z.val=45 ∨ z.val=49 ∨ z.val=53 ∨ z.val=56 ∨ z.val=58 ∨ z.val=65 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=257 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b20,b22,b24,b26,b28,b29,b32,b49,b51,b61,b64,b65,b76,b77,b86,b90,b102,b112,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have b24 : plus l z d 24 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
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
