import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4522433) (leaf 46734412128261)) (.fork (leaf 4440547) (leaf 4489617)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (.fork (leaf 66526426882121) (leaf 70926889590849)) (.fork (leaf 16084282273381965851) (leaf 128108474212521))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 136902151184565) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 442166977231)) (.fork (leaf 56628540203047) (leaf 57842559)))) (.fork (.fork (leaf 130303738880045) (.fork (leaf 70927023824959) (leaf 4506053))) (.fork (.fork (leaf 52615184480) (leaf 131407143526599)) (.fork (leaf 118209782161559) (leaf 42548682827))))) :=
  ⟨⟨⟨(monoC true 18 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(incC true 7 14 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel)),(monoC true 28 10 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide)) (by decide +kernel)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4309325) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))) (.fork (.fork (leaf 97318524526761) (leaf 107211444477955)) (.fork (leaf 1129071441495734758279360872520) (leaf 139104396091565)))) (.fork (.fork (leaf 140200551768223) (.fork (leaf 1188499817268455153417691201632) (leaf 54516201))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 72018749857795)) (.fork (leaf 138005018271867) (leaf 130303738617901))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(incC true 26 52 7 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121510599237829) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 4473269) (leaf 41206341687)) (.fork (leaf 4538759) (leaf 57236277)))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 59930162339885)) (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 56318661) (leaf 44532435656713)) (.fork (leaf 103915996946589) (leaf 689))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98] (by decide)) (by decide +kernel)),⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 4 (by decide)) (by decide +kernel)),(monoC true 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [63] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123709890961569) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 4588029) (leaf 127007486173319)) (.fork (leaf 54225993848) (leaf 55794309)))) (.fork (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630))) (.fork (.fork (leaf 440421933773) (leaf 66528440279127)) (.fork (leaf 138005018599635) (leaf 106113677893777))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 115, 67] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 472101184289) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))) (.fork (.fork (leaf 120409073868827) (leaf 56728311)) (.fork (leaf 46732801187861) (leaf 4399639)))) (.fork (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 123709085524113))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)) (.fork (leaf 139105066770555) (leaf 4407763))))) :=
  ⟨⟨⟨(incC true 27 55 8 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4391291) (.fork (leaf 124807926014083) (leaf 452503003883))) (.fork (.fork (leaf 99516876496949) (leaf 601)) (.fork (leaf 123709890928797) (leaf 4506095)))) (.fork (.fork (leaf 467537224469) (.fork (leaf 85218258280467) (leaf 673))) (.fork (.fork (leaf 69823350956079) (leaf 4571533)) (.fork (leaf 44535523155985) (leaf 4506029))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel)),(incC true 14 28 5 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 24 49 7 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4424189) (.fork (leaf 4538837) (leaf 113812943986823))) (.fork (.fork (leaf 455724622579) (leaf 42817151055)) (.fork (leaf 123710025097375) (leaf 4506097)))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275))) (.fork (.fork (leaf 99509627953203) (leaf 136903762026649)) (.fork (leaf 107213323526147) (leaf 69826438094895))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 102815008776219) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 97318390046765)) (.fork (leaf 4489723) (leaf 51809779796)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 4588005) (leaf 55450203))) (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 110511187370119) (leaf 822053845287203943693542834244))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (missingC h 41 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)) (by decide +kernel)),(carry (bothC h 33 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57285435) (.fork (leaf 4407727) (leaf 141304224686273))) (.fork (.fork (leaf 62125695672337) (leaf 119311441764505)) (.fork (leaf 4456857) (leaf 56367819)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (.fork (leaf 62127843418129) (leaf 100616656707719)) (.fork (leaf 476933612333) (leaf 48934106603593))))) :=
  ⟨⟨⟨(monoC true 25 9 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70927023808577) (.fork (leaf 1124119076801887445821395845190) (leaf 128108608430249))) (.fork (.fork (leaf 106115288719541) (leaf 43756789853)) (.fork (leaf 4407775) (leaf 94018647187587)))) (.fork (.fork (leaf 53926305) (.fork (leaf 139104664330421) (leaf 123708011454609))) (.fork (.fork (leaf 4538779) (leaf 1109271653573455062324326170688)) (.fork (leaf 48453926946) (leaf 55530505183301))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 107, 115, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 7 2 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535))) (.fork (.fork (leaf 4424185) (leaf 1049843277505555235159850156072)) (.fork (leaf 58384741) (leaf 4571561)))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)) (.fork (leaf 4571585) (leaf 49796268086))) (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 4227337))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 134702591025205) (.fork (leaf 138003407790235) (leaf 57056031))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 15940131898786537499)) (.fork (leaf 136905372803241) (leaf 136901614280873)))) (.fork (.fork (leaf 44964896879) (.fork (leaf 44535523156041) (leaf 4440533))) (.fork (.fork (leaf 69827243728991) (leaf 4587973)) (.fork (leaf 66527500754985) (leaf 118208171532423))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel)),(monoC true 24 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 67, 107] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55614063) (.fork (leaf 140202833862871) (leaf 53565813))) (.fork (.fork (leaf 88521357598865) (leaf 57465681)) (.fork (leaf 132503030849709) (leaf 67626206978075)))) (.fork (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 123709622493337)) (.fork (leaf 69826438291535) (leaf 16480603444543774819))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 54663675) (leaf 123709085573265))))) :=
  ⟨⟨⟨(monoC true 16 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel)),(monoC true 21 8 (by decide))⟩,⟨(monoC true 11 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 72022507954179) (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454))) (.fork (.fork (leaf 47834058006599) (leaf 453979579121)) (.fork (leaf 4571573) (leaf 623)))) (.fork (.fork (leaf 767577834835412069279418597398) (.fork (leaf 92918464454791) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 113811198697607) (leaf 444985893593))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel)),(incC true 9 19 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 44535388905489) (.fork (leaf 100617059377319) (leaf 58203051))) (.fork (.fork (leaf 457201197817) (leaf 4522423)) (.fork (leaf 647) (leaf 55528894341157)))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 106113677861009)) (.fork (leaf 57662313) (leaf 4530727))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩,⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 48051224604) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))) (.fork (.fork (leaf 4243795) (leaf 1247920940039705221736103870584)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 70926889607261))) (.fork (.fork (leaf 50601672770) (leaf 99516339658901)) (.fork (leaf 1079557465668652625655670014100) (leaf 4972718))))) :=
  ⟨⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (dblC h 22 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139103322218653) (.fork (leaf 911196409186092210184164016208) (leaf 57105189))) (.fork (.fork (leaf 131403384741935) (leaf 35737416622125)) (.fork (leaf 4407767) (leaf 15940171481205268579)))) (.fork (.fork (leaf 1208302022488926717672722595944) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 69823216672815)) (.fork (leaf 443643552467) (leaf 58022805))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 100, 84, 52] (by decide)) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 59 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 5 (by decide +kernel)),(monoC true 29 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4489725) (.fork (leaf 127007083520135) (leaf 53823291506))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 69827109511271) (leaf 4588017)))) (.fork (.fork (leaf 88521223381137) (.fork (leaf 57613155) (leaf 22541129293829))) (.fork (.fork (leaf 132503030833297) (leaf 4522497)) (.fork (leaf 136904298930329) (leaf 4432411))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel)),⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456905) (.fork (leaf 16228415060087103611) (leaf 464449839883))) (.fork (.fork (leaf 129207986053219) (leaf 137997098901619)) (.fork (leaf 1158785629363652716749034520660) (leaf 70927023825015)))) (.fork (.fork (.fork (leaf 52212482138) (leaf 95117218521101)) (.fork (leaf 631) (leaf 437334549187))) (.fork (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)) (.fork (leaf 4407711) (leaf 4506031))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) false) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141303956250817) (.fork (leaf 123709622509721) (leaf 76425118900227))) (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 4260169) (leaf 138004481728715)))) (.fork (.fork (leaf 4538777) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 100617059360903)) (.fork (leaf 58399683) (leaf 11545476112387))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 96218744217647) (.fork (leaf 140204578824383) (leaf 132506789388457))) (.fork (.fork (leaf 458543538941) (leaf 655)) (.fork (leaf 53959077) (leaf 473577759523)))) (.fork (.fork (.fork (leaf 99517816021045) (leaf 583)) (.fork (leaf 101716972740661) (leaf 83022322917507))) (.fork (.fork (leaf 88521223397517) (leaf 56908557)) (.fork (leaf 4424129) (leaf 48856629288))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 18 37 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 7 4 (by decide)),(incC true 28 56 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),(monoC true 23 8 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55073325) (.fork (leaf 935920755438411884356153589818) (leaf 4497955))) (.fork (.fork (leaf 4424105) (leaf 58384761)) (.fork (leaf 4555177) (leaf 140204713140347)))) (.fork (.fork (leaf 4587985) (.fork (leaf 4555201) (leaf 55530505150469))) (.fork (.fork (leaf 4473315) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593))))) :=
  ⟨⟨⟨(monoC true 13 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 1223161534459014884902752075886) (leaf 121506572230797))) (.fork (.fork (leaf 4432411) (leaf 16079778123998781467)) (.fork (leaf 458812007165) (leaf 101716973658265)))) (.fork (.fork (.fork (leaf 665) (leaf 4440461)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 635))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel))⟩,⟨(incC true 18 37 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 1 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 106114751783085) (leaf 1129071441495703231432567619656)) (.fork (leaf 56531679) (leaf 54532587)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 72019286728707) (leaf 138004481663099))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860)) (.fork (leaf 55401045) (leaf 615))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(monoC true 10 6 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,⟨(monoC true 15 4 (by decide)),(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 767577834835439090877182820374) (.fork (leaf 35736342732817) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 132507192074449) (leaf 141304358772929)) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))) (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 96217938911367)) (.fork (leaf 54303183) (leaf 4407759))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 79, 87] (by decide)) (by decide +kernel))⟩,⟨(monoC true 9 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 70926621122649) (.fork (leaf 99517413531813) (leaf 58186665))) (.fork (.fork (leaf 141304358985975) (leaf 54494462076)) (.fork (leaf 457066963705) (leaf 645)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603))) (.fork (.fork (leaf 57645927) (leaf 40134925950981)) (.fork (leaf 68725718556749) (leaf 569))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4587977) (leaf 132507192058031))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)) (.fork (leaf 46732801122309) (leaf 129208120270947)))) (.fork (.fork (.fork (leaf 114909770817677) (leaf 54876693)) (.fork (leaf 132505178546321) (leaf 137997233119347))) (.fork (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928)) (.fork (leaf 58384717) (leaf 140204578857083))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel)),(incC true 22 44 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440531) (.fork (leaf 124808194449539) (leaf 134705812644067))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 4342025) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 57088803) (.fork (leaf 66526426865737) (leaf 119307280490633))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 87420906365063))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel)),(monoC true 14 6 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 24 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 79] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 443509318355) (.fork (leaf 58006419) (leaf 4440573))) (.fork (.fork (leaf 4587989) (leaf 639)) (.fork (leaf 140202833862815) (leaf 4530727)))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 106114751766673)) (.fork (leaf 16480616639220310139) (leaf 4440557))) (.fork (.fork (leaf 120407194820635) (leaf 45631544647683)) (.fork (leaf 46843117578) (leaf 4588001))))) :=
  ⟨⟨⟨(incC true 8 16 4 (by decide +kernel)),⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 53 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 130304007577645) (.fork (leaf 4522491) (leaf 96210556149799))) (.fork (.fork (leaf 51944013910) (leaf 87421443301511)) (.fork (leaf 454248047345) (leaf 629)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892))) (.fork (.fork (leaf 141304224555201) (leaf 16228362279233740827)) (.fork (leaf 138004616012003) (leaf 4473241))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)) (by decide +kernel))⟩,⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 445254361817)) (.fork (leaf 931005867666333555936184696888) (leaf 4407799)))) (.fork (.fork (.fork (leaf 58383297) (leaf 105015105904687)) (.fork (leaf 140204578889919) (leaf 136905372803301))) (.fork (.fork (leaf 55958169) (leaf 101717107974313)) (.fork (leaf 653) (leaf 111610833232003))))) :=
  ⟨⟨⟨(incC true 20 41 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel)),(incC true 9 19 6 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670))) (.fork (.fork (leaf 99513654485013) (leaf 4596271)) (.fork (leaf 4571547) (leaf 56892171)))) (.fork (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 42336097181701) (leaf 129207851311203))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 55056939)) (.fork (leaf 137996964552795) (leaf 4456953))))) :=
  ⟨⟨⟨(monoC true 7 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 58384743) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4596271) (leaf 4571537)))) (.fork (.fork (leaf 452368769771) (.fork (leaf 4260105) (leaf 103915996749877))) (.fork (.fork (leaf 96218475782191) (leaf 15935627749403353115)) (.fork (leaf 132506789159081) (leaf 56138415))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),⟨(endC h 50 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 14 28 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 61 45 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),(monoC true 19 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136901614280857) (.fork (leaf 671) (leaf 4505997))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 4473301)))) (.fork (.fork (leaf 455590388467) (.fork (leaf 5218380) (leaf 123710025162911))) (.fork (.fork (leaf 53582199) (leaf 4456945)) (.fork (leaf 106113677910169) (leaf 470758843163))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 5 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 16 32 6 (by decide +kernel)),⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel)),(incC true 26 52 9 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 16476099295160590435) (leaf 87421577486363))) (.fork (.fork (leaf 463241732871) (leaf 125909315919971)) (.fork (leaf 4522465) (leaf 54680061)))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 97318390243373)) (.fork (leaf 4407803) (leaf 4268551))) (.fork (.fork (leaf 1119161876109595754168954421316) (leaf 56630151028807)) (.fork (leaf 4506085) (leaf 55433817))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)) (by decide +kernel)),(monoC true 11 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 24740957888517) (.fork (leaf 41877512257) (leaf 110510650499207))) (.fork (.fork (leaf 435857973953) (leaf 122606218076311)) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 35737416605713) (leaf 4243739))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4506089)) (.fork (leaf 123709622067353) (leaf 56351433))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 14, 22] (by decide)) (by decide +kernel)),⟨(carry (bothC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 3 7 2 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)) (by decide +kernel)),(monoC true 20 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141302345441489) (.fork (leaf 54335955) (leaf 4506063))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 70927023808625) (leaf 55827081)))) (.fork (.fork (.fork (leaf 4555191) (leaf 43488321625)) (.fork (leaf 1183547452611514839356069757022) (leaf 85221614641283))) (.fork (.fork (leaf 136905641074869) (leaf 123705863905425)) (.fork (leaf 472369652513) (leaf 68725718491165))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 128] (by decide)) (by decide +kernel)),⟨(monoC true 9 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel)),(incC true 30 61 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)) (by decide +kernel)),(monoC true 17 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 127, 47] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 38655893521) (.fork (leaf 132507191861423) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 48185458718) (leaf 54431396159491)) (.fork (leaf 990414902064898750246649135120) (leaf 55024167)))) (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4325717) (leaf 140204578398331))) (.fork (.fork (leaf 117110136316053) (leaf 452771472107)) (.fork (leaf 4424117) (leaf 4473223))))) :=
  ⟨⟨⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 14 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel)),(incC true 14 28 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 53002939) (.fork (leaf 88521357615255) (leaf 467805692693))) (.fork (.fork (leaf 141304358969537) (leaf 26941189365777)) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349)))) (.fork (.fork (.fork (leaf 15935667331822084195) (leaf 57730333745161)) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))) (.fork (.fork (leaf 138001260044443) (leaf 681)) (.fork (leaf 475322802985) (leaf 66528440164439))))) :=
  ⟨⟨⟨(incC true 2 4 1 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 29 59 10 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522493) (.fork (leaf 4235779) (leaf 55777923))) (.fork (.fork (leaf 43085619283) (leaf 66524279119913)) (.fork (leaf 53746059) (leaf 138005152948451)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 40133315338245) (leaf 99513654485043))) (.fork (.fork (leaf 136903761928345) (leaf 16223910910703919227)) (.fork (leaf 56711925) (leaf 47245819920))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(monoC true 17 5 (by decide))⟩⟩,⟨⟨(carry (bothC h 40 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel))⟩,⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 125 61 (by decide) true) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 133606032564323) (.fork (leaf 137997098901611) (leaf 141303956185305))) (.fork (.fork (leaf 58384695) (leaf 103915459813421)) (.fork (leaf 70927023825007) (leaf 4440517)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 100615582834823) (leaf 42414448713))) (.fork (.fork (leaf 66528306044981) (leaf 1228113899115955196763739390064)) (.fork (leaf 141303956119745) (leaf 80823165411331))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 4571545) (leaf 56498907))) (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)))) (.fork (.fork (leaf 931005867666333557036501631032) (.fork (leaf 478410187567) (leaf 37933755179011))) (.fork (.fork (leaf 131403384971311) (leaf 135804653068439)) (.fork (leaf 70926889590897) (leaf 4407751))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel)),(monoC true 21 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel)),⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55990941) (.fork (leaf 106115288703145) (leaf 442032743119))) (.fork (.fork (leaf 57826173) (leaf 134702322065461)) (.fork (leaf 91818415939715) (leaf 121506840682651)))) (.fork (.fork (.fork (leaf 466194883345) (leaf 4456897)) (.fork (leaf 4243813) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4424081) (leaf 451160662759)) (.fork (leaf 139105066262651) (leaf 4522489))))) :=
  ⟨⟨⟨(monoC true 18 7 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(incC true 7 14 4 (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 9 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 64328208916533))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)) (.fork (leaf 97318524526737) (leaf 139104127590573)))) (.fork (.fork (leaf 102814874558491) (.fork (leaf 463107498759) (leaf 132506252353743))) (.fork (.fork (leaf 4260217) (leaf 72020360470531)) (.fork (leaf 95119232573485) (leaf 138004481400955))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),⟨(endC h 61 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),⟨(incC true 21 42 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 886434585716887172541300916262) (.fork (leaf 51272843340) (leaf 4440549))) (.fork (.fork (leaf 55417431) (leaf 4555189)) (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 84122371432583)) (.fork (leaf 53188935) (leaf 4334095))) (.fork (.fork (leaf 57252663) (leaf 141304224751857)) (.fork (leaf 26941055115281) (leaf 120406925860891))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)) (by decide +kernel)),⟨(carry (missingC h 37 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩,⟨(monoC true 3 1 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 119311039013061) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 4358527)) (.fork (leaf 54628696190) (leaf 55810695))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(monoC true 9 4 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 4 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 62 (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473271) (.fork (leaf 43354087511) (leaf 440556167885))) (.fork (.fork (leaf 66528440148023) (leaf 139104933028021)) (.fork (leaf 123708011454621) (leaf 472235418401)))) (.fork (.fork (.fork (leaf 4440499) (leaf 51132995575837)) (.fork (leaf 99513654517813) (leaf 4407707))) (.fork (.fork (leaf 133606166782051) (leaf 54893079)) (.fork (leaf 132506252353681) (leaf 137997233119339))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel)),(monoC true 12 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4211027) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719))) (.fork (.fork (leaf 4243797) (leaf 140204578791547)) (.fork (leaf 124808731320451) (leaf 50467438656)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 116008879808643) (leaf 452637237995))) (.fork (.fork (leaf 4374793) (leaf 134702322327605)) (.fork (leaf 4407687) (leaf 467671458581))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 38 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (missingC h 31 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel)),(incC true 14 28 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 131404458745903) (.fork (leaf 141304358969585) (leaf 26941189365801))) (.fork (.fork (leaf 136905775325399) (leaf 119311039013063)) (.fork (leaf 460154348287) (leaf 138001528610971)))) (.fork (.fork (leaf 679) (.fork (leaf 96216999387271) (leaf 54155709))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 4571565)) (.fork (leaf 4465183) (leaf 945862961526514563876414799934))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 118210990497927) (.fork (leaf 66527500738633) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 43433863553039)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 4555249) (leaf 123708011454623))) (.fork (.fork (leaf 132504104607917) (leaf 123709622395033)) (.fork (leaf 16476112489837125755) (leaf 56695539))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 127008962797667) (.fork (leaf 54712833) (leaf 137997233135739))) (.fork (.fork (leaf 95118829920301) (leaf 1158785629216065251710269030484)) (.fork (leaf 100615985504407) (leaf 42280214599)))) (.fork (.fork (.fork (leaf 4440541) (leaf 92919001391241)) (.fork (leaf 1025081454921766890906921844766) (leaf 141303956250849))) (.fork (.fork (leaf 128107668971721) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 4522393))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),⟨(monoC true 11 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 116] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 93 77 13 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 4456951)) (.fork (leaf 127004935774343) (leaf 478275953455)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 441898509007))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel)),(monoC true 18 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(incC true 7 14 3 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 78624276406403))) (.fork (.fork (leaf 4506059) (leaf 466060649233)) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 1148880900271092483464258715728))) (.fork (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 841863304062557166928214507588))))) :=
  ⟨⟨⟨(monoC true 28 8 (by decide)),⟨(carry (bothC h 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,⟨(incC true 13 26 5 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 120, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 124807791796355) (leaf 65427989127267))) (.fork (.fork (leaf 50064736314) (leaf 85222151577731)) (.fork (leaf 55237185) (leaf 40266702889)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 109411541508227) (leaf 57072417))) (.fork (.fork (leaf 131403384938543) (leaf 136904835670185)) (.fork (leaf 56154801) (leaf 45099130993))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(monoC true 14 5 (by decide)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 123710025179345) (.fork (leaf 443375084243) (leaf 57990033))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)) (.fork (leaf 53286355050) (leaf 55630449)))) (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 5218508)) (.fork (leaf 66524279136309) (leaf 4489713))) (.fork (.fork (leaf 123705863954585) (leaf 97318390276241)) (.fork (leaf 67626072694811) (leaf 1267728283084220674327277469824))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)) (by decide +kernel)),⟨(incC true 8 16 3 (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(monoC true 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel)),(carry (dblC h 37 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 61029808201775) (leaf 1218209169838954549289179250796))) (.fork (.fork (leaf 127008827564131) (leaf 4538849)) (.fork (leaf 4325753) (leaf 103915728511021)))) (.fork (.fork (leaf 4440571) (.fork (leaf 121510330671253) (leaf 454113813233))) (.fork (.fork (leaf 42334217674757) (leaf 625)) (.fork (leaf 767577834835439091427274276902) (leaf 1178586625400023222798062420060))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 114, 126, 102, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [31] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 67627817787491) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 141304224686305) (leaf 62126769446957)) (.fork (leaf 4424089) (leaf 461630923525)))) (.fork (.fork (leaf 445120127705) (.fork (leaf 58219437) (leaf 457335431929))) (.fork (.fork (leaf 649) (leaf 131405666967751)) (.fork (leaf 139104664461493) (leaf 123708011454617))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 9 19 5 (by decide +kernel)),⟨(monoC true 30 11 (by decide)),(incC true 17 35 8 (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571571) (.fork (leaf 577) (leaf 4563499))) (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093)))) (.fork (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 1049843277800703140339202981928) (leaf 138005018534011))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318389293101) (.fork (leaf 125908377215173) (leaf 4440501))) (.fork (.fork (leaf 69825364418639) (leaf 141304358904033)) (.fork (leaf 62125695688749) (leaf 86322064891931)))) (.fork (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 1010224360840251973481320742936)) (.fork (leaf 26940249612297) (leaf 106115557138605))) (.fork (.fork (leaf 4366867) (leaf 46173003905)) (.fork (leaf 443777786579) (leaf 123710025113807))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (bothC h 63 (by decide)) (by decide +kernel))⟩,⟨(incC true 8 16 6 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58039191) (.fork (leaf 66528037642313) (leaf 643))) (.fork (.fork (leaf 53762445) (leaf 69827109511223)) (.fork (leaf 138005287166179) (leaf 123705863938201)))) (.fork (.fork (leaf 57629541) (.fork (leaf 4588033) (leaf 4506057))) (.fork (.fork (leaf 464584073995) (leaf 29139004465157)) (.fork (leaf 47380054034) (leaf 125909316690019))))) :=
  ⟨⟨⟨(monoC true 29 11 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 27 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54843921) (.fork (leaf 132506252353737) (leaf 137997098901595))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 62129454243913)) (.fork (leaf 118207768879239) (leaf 633)))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 437468783299)) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 57432909) (leaf 141303419248833)) (.fork (leaf 99517815234611) (leaf 119311441666201))))) :=
  ⟨⟨⟨(monoC true 12 3 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 89619258433539) (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 4309321)) (.fork (leaf 132507057823917) (leaf 87421711769627)))) (.fork (.fork (leaf 56515293) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527)) (.fork (leaf 7129) (leaf 85218258296859))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 21 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)) (by decide +kernel)),(monoC true 10 4 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 458677773053) (leaf 106115288703129))) (.fork (.fork (leaf 980510172086854270676569718796) (leaf 473711993635)) (.fork (leaf 138003542139035) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 4407779)) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),⟨(incC true 18 37 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 70 [69, 72, 66, 78, 102, 6] (by decide)) (by decide +kernel)),(incC true 28 56 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel)),(monoC true 23 9 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4522433) (leaf 46734412128261)) (.fork (leaf 4440547) (leaf 4489617)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (.fork (leaf 66526426882121) (leaf 70926889590849)) (.fork (leaf 16084282273381965851) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 56007327) (.fork (leaf 136902151184565) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 442166977231)) (.fork (leaf 56628540203047) (leaf 57842559)))) (.fork (.fork (leaf 130303738880045) (.fork (leaf 70927023824959) (leaf 4506053))) (.fork (.fork (leaf 52615184480) (leaf 131407143526599)) (.fork (leaf 118209782161559) (leaf 42548682827)))))) (.fork (.fork (.fork (.fork (leaf 4309325) (.fork (leaf 1228109365533442170262822191216) (leaf 470490374939))) (.fork (.fork (leaf 97318524526761) (leaf 107211444477955)) (.fork (leaf 1129071441495734758279360872520) (leaf 139104396091565)))) (.fork (.fork (leaf 140200551768223) (.fork (leaf 1188499817268455153417691201632) (leaf 54516201))) (.fork (.fork (leaf 931005867666333557036501762136) (leaf 72018749857795)) (.fork (leaf 138005018271867) (leaf 130303738617901))))) (.fork (.fork (.fork (leaf 121510599237829) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 4473269) (leaf 41206341687)) (.fork (leaf 4538759) (leaf 57236277)))) (.fork (.fork (.fork (leaf 141304358904001) (leaf 59930162339885)) (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072))) (.fork (.fork (leaf 56318661) (leaf 44532435656713)) (.fork (leaf 103915996946589) (leaf 689))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709890961569) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 4588029) (leaf 127007486173319)) (.fork (leaf 54225993848) (leaf 55794309)))) (.fork (.fork (leaf 4407735) (.fork (leaf 43219853397) (leaf 1183547452574598831010953281630))) (.fork (.fork (leaf 440421933773) (leaf 66528440279127)) (.fork (leaf 138005018599635) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 472101184289) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))) (.fork (.fork (leaf 120409073868827) (leaf 56728311)) (.fork (leaf 46732801187861) (leaf 4399639)))) (.fork (.fork (leaf 125909316427875) (.fork (leaf 54860307) (leaf 123709085524113))) (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)) (.fork (leaf 139105066770555) (leaf 4407763)))))) (.fork (.fork (.fork (.fork (leaf 4391291) (.fork (leaf 124807926014083) (leaf 452503003883))) (.fork (.fork (leaf 99516876496949) (leaf 601)) (.fork (leaf 123709890928797) (leaf 4506095)))) (.fork (.fork (leaf 467537224469) (.fork (leaf 85218258280467) (leaf 673))) (.fork (.fork (leaf 69823350956079) (leaf 4571533)) (.fork (leaf 44535523155985) (leaf 4506029))))) (.fork (.fork (.fork (leaf 4424189) (.fork (leaf 4538837) (leaf 113812943986823))) (.fork (.fork (leaf 455724622579) (leaf 42817151055)) (.fork (leaf 123710025097375) (leaf 4506097)))) (.fork (.fork (.fork (leaf 106113677910161) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275))) (.fork (.fork (leaf 99509627953203) (leaf 136903762026649)) (.fork (leaf 107213323526147) (leaf 69826438094895)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102815008776219) (.fork (leaf 141304358510783) (leaf 4563499))) (.fork (.fork (leaf 54696447) (leaf 97318390046765)) (.fork (leaf 4489723) (leaf 51809779796)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 4588005) (leaf 55450203))) (.fork (.fork (leaf 42334217805837) (leaf 42145980485)) (.fork (leaf 110511187370119) (leaf 822053845287203943693542834244))))) (.fork (.fork (.fork (leaf 57285435) (.fork (leaf 4407727) (leaf 141304224686273))) (.fork (.fork (leaf 62125695672337) (leaf 119311441764505)) (.fork (leaf 4456857) (leaf 56367819)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 124801751244899) (leaf 54352341))) (.fork (.fork (leaf 62127843418129) (leaf 100616656707719)) (.fork (leaf 476933612333) (leaf 48934106603593)))))) (.fork (.fork (.fork (.fork (leaf 70927023808577) (.fork (leaf 1124119076801887445821395845190) (leaf 128108608430249))) (.fork (.fork (leaf 106115288719541) (leaf 43756789853)) (.fork (leaf 4407775) (leaf 94018647187587)))) (.fork (.fork (leaf 53926305) (.fork (leaf 139104664330421) (leaf 123708011454609))) (.fork (.fork (leaf 4538779) (leaf 1109271653573455062324326170688)) (.fork (leaf 48453926946) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 129207851573347) (.fork (leaf 990414902064831194602836918288) (leaf 450892194535))) (.fork (.fork (leaf 4424185) (leaf 1049843277505555235159850156072)) (.fork (leaf 58384741) (leaf 4571561)))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)) (.fork (leaf 4571585) (leaf 49796268086))) (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 55220799) (leaf 4227337))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134702591025205) (.fork (leaf 138003407790235) (leaf 57056031))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 15940131898786537499)) (.fork (leaf 136905372803241) (leaf 136901614280873)))) (.fork (.fork (leaf 44964896879) (.fork (leaf 44535523156041) (leaf 4440533))) (.fork (.fork (leaf 69827243728991) (leaf 4587973)) (.fork (leaf 66527500754985) (leaf 118208171532423))))) (.fork (.fork (.fork (leaf 55614063) (.fork (leaf 140202833862871) (leaf 53565813))) (.fork (.fork (leaf 88521357598865) (leaf 57465681)) (.fork (leaf 132503030849709) (leaf 67626206978075)))) (.fork (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 123709622493337)) (.fork (leaf 69826438291535) (leaf 16480603444543774819))) (.fork (.fork (leaf 120407060602907) (leaf 56548065)) (.fork (leaf 54663675) (leaf 123709085573265)))))) (.fork (.fork (.fork (.fork (leaf 72022507954179) (.fork (leaf 1252872095844639916863203786938) (leaf 51407077454))) (.fork (.fork (leaf 47834058006599) (leaf 453979579121)) (.fork (leaf 4571573) (leaf 623)))) (.fork (.fork (leaf 767577834835412069279418597398) (.fork (leaf 92918464454791) (leaf 1010214688548219814063071363096))) (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 113811198697607) (leaf 444985893593))))) (.fork (.fork (.fork (leaf 44535388905489) (.fork (leaf 100617059377319) (leaf 58203051))) (.fork (.fork (leaf 457201197817) (leaf 4522423)) (.fork (leaf 647) (leaf 55528894341157)))) (.fork (.fork (.fork (leaf 136905641205941) (leaf 106113677861009)) (.fork (leaf 57662313) (leaf 4530727))) (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48051224604) (.fork (leaf 990414902064898750246514917392) (leaf 137997233119323))) (.fork (.fork (leaf 4243795) (leaf 1247920940039705221736103870584)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725)))) (.fork (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 70926889607261))) (.fork (.fork (leaf 50601672770) (leaf 99516339658901)) (.fork (leaf 1079557465668652625655670014100) (leaf 4972718))))) (.fork (.fork (.fork (leaf 139103322218653) (.fork (leaf 911196409186092210184164016208) (leaf 57105189))) (.fork (.fork (leaf 131403384741935) (leaf 35737416622125)) (.fork (leaf 4407767) (leaf 15940171481205268579)))) (.fork (.fork (leaf 1208302022488926717672722595944) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 45636067449) (leaf 69823216672815)) (.fork (leaf 443643552467) (leaf 58022805)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (.fork (leaf 127007083520135) (leaf 53823291506))) (.fork (.fork (leaf 641) (leaf 128106594902153)) (.fork (leaf 69827109511271) (leaf 4588017)))) (.fork (.fork (leaf 88521223381137) (.fork (leaf 57613155) (leaf 22541129293829))) (.fork (.fork (leaf 132503030833297) (leaf 4522497)) (.fork (leaf 136904298930329) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4456905) (.fork (leaf 16228415060087103611) (leaf 464449839883))) (.fork (.fork (leaf 129207986053219) (leaf 137997098901619)) (.fork (leaf 1158785629363652716749034520660) (leaf 70927023825015)))) (.fork (.fork (.fork (leaf 52212482138) (leaf 95117218521101)) (.fork (leaf 631) (leaf 437334549187))) (.fork (.fork (leaf 68727597867061) (leaf 1228113899115946189564484649072)) (.fork (leaf 4407711) (leaf 4506031))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956250817) (.fork (leaf 123709622509721) (leaf 76425118900227))) (.fork (.fork (leaf 69826572574823) (leaf 16516663028424859803)) (.fork (leaf 4260169) (leaf 138004481728715)))) (.fork (.fork (leaf 4538777) (.fork (leaf 124801482776611) (leaf 1188499817268455153417153937504))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 100617059360903)) (.fork (leaf 58399683) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 96218744217647) (.fork (leaf 140204578824383) (leaf 132506789388457))) (.fork (.fork (leaf 458543538941) (leaf 655)) (.fork (leaf 53959077) (leaf 473577759523)))) (.fork (.fork (.fork (leaf 99517816021045) (leaf 583)) (.fork (leaf 101716972740661) (leaf 83022322917507))) (.fork (.fork (leaf 88521223397517) (leaf 56908557)) (.fork (leaf 4424129) (leaf 48856629288)))))) (.fork (.fork (.fork (.fork (leaf 55073325) (.fork (leaf 935920755438411884356153589818) (leaf 4497955))) (.fork (.fork (leaf 4424105) (leaf 58384761)) (.fork (leaf 4555177) (leaf 140204713140347)))) (.fork (.fork (leaf 4587985) (.fork (leaf 4555201) (leaf 55530505150469))) (.fork (.fork (leaf 4473315) (leaf 4506001)) (.fork (leaf 101716973494325) (leaf 593))))) (.fork (.fork (.fork (leaf 138003407855771) (.fork (leaf 1223161534459014884902752075886) (leaf 121506572230797))) (.fork (.fork (leaf 4432411) (leaf 16079778123998781467)) (.fork (leaf 458812007165) (leaf 101716973658265)))) (.fork (.fork (.fork (leaf 665) (leaf 4440461)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 66527500755017) (leaf 52883652708)) (.fork (leaf 455456154355) (leaf 635)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329169461) (.fork (leaf 1228113899115955198964373258352) (leaf 57449295))) (.fork (.fork (leaf 106114751783085) (leaf 1129071441495703231432567619656)) (.fork (leaf 56531679) (leaf 54532587)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 72019286728707) (leaf 138004481663099))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 1119166712108040132263515553860)) (.fork (leaf 55401045) (leaf 615))))) (.fork (.fork (.fork (leaf 767577834835439090877182820374) (.fork (leaf 35736342732817) (leaf 822053845287203943693542785036))) (.fork (.fork (leaf 132507192074449) (leaf 141304358772929)) (.fork (leaf 68726792233005) (leaf 16516627844052246619)))) (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 139100905971885) (leaf 124801482793059))) (.fork (.fork (leaf 5014110) (leaf 96217938911367)) (.fork (leaf 54303183) (leaf 4407759)))))) (.fork (.fork (.fork (.fork (leaf 70926621122649) (.fork (leaf 99517413531813) (leaf 58186665))) (.fork (.fork (leaf 141304358985975) (leaf 54494462076)) (.fork (leaf 457066963705) (leaf 645)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603))) (.fork (.fork (leaf 57645927) (leaf 40134925950981)) (.fork (leaf 68725718556749) (leaf 569))))) (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4587977) (leaf 132507192058031))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 464718308107)) (.fork (leaf 46732801122309) (leaf 129208120270947)))) (.fork (.fork (.fork (leaf 114909770817677) (leaf 54876693)) (.fork (leaf 132505178546321) (leaf 137997233119347))) (.fork (.fork (leaf 48934106603603) (leaf 1247920940039705215139034103928)) (.fork (leaf 58384717) (leaf 140204578857083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440531) (.fork (leaf 124808194449539) (leaf 134705812644067))) (.fork (.fork (leaf 98416693764227) (leaf 55253571)) (.fork (leaf 4342025) (leaf 965653078595662189055595044870)))) (.fork (.fork (leaf 57088803) (.fork (leaf 66526426865737) (leaf 119307280490633))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 443509318355) (.fork (leaf 58006419) (leaf 4440573))) (.fork (.fork (leaf 4587989) (leaf 639)) (.fork (leaf 140202833862815) (leaf 4530727)))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 106114751766673)) (.fork (leaf 16480616639220310139) (leaf 4440557))) (.fork (.fork (leaf 120407194820635) (leaf 45631544647683)) (.fork (leaf 46843117578) (leaf 4588001)))))) (.fork (.fork (.fork (.fork (leaf 130304007577645) (.fork (leaf 4522491) (leaf 96210556149799))) (.fork (.fork (leaf 51944013910) (leaf 87421443301511)) (.fork (leaf 454248047345) (leaf 629)))) (.fork (.fork (leaf 110512261111943) (.fork (leaf 67627683438675) (leaf 822024830477183337389646970892))) (.fork (.fork (leaf 141304224555201) (leaf 16228362279233740827)) (.fork (leaf 138004616012003) (leaf 4473241))))) (.fork (.fork (.fork (leaf 461765157637) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 445254361817)) (.fork (leaf 931005867666333555936184696888) (leaf 4407799)))) (.fork (.fork (.fork (leaf 58383297) (leaf 105015105904687)) (.fork (leaf 140204578889919) (leaf 136905372803301))) (.fork (.fork (leaf 55958169) (leaf 101717107974313)) (.fork (leaf 653) (leaf 111610833232003)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53942691) (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670))) (.fork (.fork (leaf 99513654485013) (leaf 4596271)) (.fork (leaf 4571547) (leaf 56892171)))) (.fork (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 42336097181701) (leaf 129207851311203))) (.fork (.fork (leaf 990414901474535384244131266576) (leaf 55056939)) (.fork (leaf 137996964552795) (leaf 4456953))))) (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 58384743) (leaf 841863303177095435342177665044))) (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4596271) (leaf 4571537)))) (.fork (.fork (leaf 452368769771) (.fork (leaf 4260105) (leaf 103915996749877))) (.fork (.fork (leaf 96218475782191) (leaf 15935627749403353115)) (.fork (leaf 132506789159081) (leaf 56138415)))))) (.fork (.fork (.fork (.fork (leaf 136901614280857) (.fork (leaf 671) (leaf 4505997))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 4473301)))) (.fork (.fork (leaf 455590388467) (.fork (leaf 5218380) (leaf 123710025162911))) (.fork (.fork (leaf 53582199) (leaf 4456945)) (.fork (leaf 106113677910169) (leaf 470758843163))))) (.fork (.fork (.fork (leaf 106114751766697) (.fork (leaf 16476099295160590435) (leaf 87421577486363))) (.fork (.fork (leaf 463241732871) (leaf 125909315919971)) (.fork (leaf 4522465) (leaf 54680061)))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 97318390243373)) (.fork (leaf 4407803) (leaf 4268551))) (.fork (.fork (leaf 1119161876109595754168954421316) (leaf 56630151028807)) (.fork (leaf 4506085) (leaf 55433817))))))) (.fork (.fork (.fork (.fork (.fork (leaf 24740957888517) (.fork (leaf 41877512257) (leaf 110510650499207))) (.fork (.fork (leaf 435857973953) (leaf 122606218076311)) (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 35737416605713) (leaf 4243739))) (.fork (.fork (leaf 812149115899509319876720771140) (leaf 4506089)) (.fork (leaf 123709622067353) (leaf 56351433))))) (.fork (.fork (.fork (leaf 141302345441489) (.fork (leaf 54335955) (leaf 4506063))) (.fork (.fork (leaf 96218610196615) (leaf 476799378221)) (.fork (leaf 70927023808625) (leaf 55827081)))) (.fork (.fork (.fork (leaf 4555191) (leaf 43488321625)) (.fork (leaf 1183547452611514839356069757022) (leaf 85221614641283))) (.fork (.fork (leaf 136905641074869) (leaf 123705863905425)) (.fork (leaf 472369652513) (leaf 68725718491165)))))) (.fork (.fork (.fork (.fork (leaf 38655893521) (.fork (leaf 132507191861423) (leaf 1109271653573446052925511303232))) (.fork (.fork (leaf 48185458718) (leaf 54431396159491)) (.fork (leaf 990414902064898750246649135120) (leaf 55024167)))) (.fork (.fork (leaf 1247920940039705221737177612408) (.fork (leaf 4325717) (leaf 140204578398331))) (.fork (.fork (leaf 117110136316053) (leaf 452771472107)) (.fork (leaf 4424117) (leaf 4473223))))) (.fork (.fork (.fork (leaf 53002939) (.fork (leaf 88521357615255) (leaf 467805692693))) (.fork (.fork (leaf 141304358969537) (leaf 26941189365777)) (.fork (leaf 698225385127853240133640929290) (leaf 62129722466349)))) (.fork (.fork (.fork (leaf 15935667331822084195) (leaf 57730333745161)) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399))) (.fork (.fork (leaf 138001260044443) (leaf 681)) (.fork (leaf 475322802985) (leaf 66528440164439)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522493) (.fork (leaf 4235779) (leaf 55777923))) (.fork (.fork (leaf 43085619283) (leaf 66524279119913)) (.fork (leaf 53746059) (leaf 138005152948451)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 40133315338245) (leaf 99513654485043))) (.fork (.fork (leaf 136903761928345) (leaf 16223910910703919227)) (.fork (leaf 56711925) (leaf 47245819920))))) (.fork (.fork (.fork (leaf 133606032564323) (.fork (leaf 137997098901611) (leaf 141303956185305))) (.fork (.fork (leaf 58384695) (leaf 103915459813421)) (.fork (leaf 70927023825007) (leaf 4440517)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 100615582834823) (leaf 42414448713))) (.fork (.fork (leaf 66528306044981) (leaf 1228113899115955196763739390064)) (.fork (leaf 141303956119745) (leaf 80823165411331)))))) (.fork (.fork (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 4571545) (leaf 56498907))) (.fork (.fork (leaf 124802288148579) (leaf 133)) (.fork (leaf 1188499817268455153417690808416) (leaf 54483429)))) (.fork (.fork (leaf 931005867666333557036501631032) (.fork (leaf 478410187567) (leaf 37933755179011))) (.fork (.fork (leaf 131403384971311) (leaf 135804653068439)) (.fork (leaf 70926889590897) (leaf 4407751))))) (.fork (.fork (.fork (leaf 55990941) (.fork (leaf 106115288703145) (leaf 442032743119))) (.fork (.fork (leaf 57826173) (leaf 134702322065461)) (.fork (leaf 91818415939715) (leaf 121506840682651)))) (.fork (.fork (.fork (leaf 466194883345) (leaf 4456897)) (.fork (leaf 4243813) (leaf 1193447346517305449837751713954))) (.fork (.fork (leaf 4424081) (leaf 451160662759)) (.fork (leaf 139105066262651) (leaf 4522489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456873) (.fork (leaf 58384765) (leaf 64328208916533))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 470624609051)) (.fork (leaf 97318524526737) (leaf 139104127590573)))) (.fork (.fork (leaf 102814874558491) (.fork (leaf 463107498759) (leaf 132506252353743))) (.fork (.fork (leaf 4260217) (leaf 72020360470531)) (.fork (leaf 95119232573485) (leaf 138004481400955))))) (.fork (.fork (.fork (leaf 886434585716887172541300916262) (.fork (leaf 51272843340) (leaf 4440549))) (.fork (.fork (leaf 55417431) (leaf 4555189)) (.fork (leaf 41743278143) (leaf 767577834835439091427274178582)))) (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 84122371432583)) (.fork (leaf 53188935) (leaf 4334095))) (.fork (.fork (leaf 57252663) (leaf 141304224751857)) (.fork (leaf 26941055115281) (leaf 120406925860891)))))) (.fork (.fork (.fork (.fork (leaf 119311039013061) (.fork (leaf 16512123694669062235) (leaf 1010224359954776731096469012504))) (.fork (.fork (leaf 56335047) (leaf 124801751228515)) (.fork (leaf 5014111) (leaf 54319569)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 4358527)) (.fork (leaf 54628696190) (leaf 55810695))))) (.fork (.fork (.fork (leaf 4473271) (.fork (leaf 43354087511) (leaf 440556167885))) (.fork (.fork (leaf 66528440148023) (leaf 139104933028021)) (.fork (leaf 123708011454621) (leaf 472235418401)))) (.fork (.fork (.fork (leaf 4440499) (leaf 51132995575837)) (.fork (leaf 99513654517813) (leaf 4407707))) (.fork (.fork (leaf 133606166782051) (leaf 54893079)) (.fork (leaf 132506252353681) (leaf 137997233119339))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211027) (.fork (leaf 1247918824308831417896466317432) (leaf 58384719))) (.fork (.fork (leaf 4243797) (leaf 140204578791547)) (.fork (leaf 124808731320451) (leaf 50467438656)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 116008879808643) (leaf 452637237995))) (.fork (.fork (leaf 4374793) (leaf 134702322327605)) (.fork (leaf 4407687) (leaf 467671458581))))) (.fork (.fork (.fork (leaf 131404458745903) (.fork (leaf 141304358969585) (leaf 26941189365801))) (.fork (.fork (leaf 136905775325399) (leaf 119311039013063)) (.fork (leaf 460154348287) (leaf 138001528610971)))) (.fork (.fork (leaf 679) (.fork (leaf 96216999387271) (leaf 54155709))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 4571565)) (.fork (leaf 4465183) (leaf 945862961526514563876414799934)))))) (.fork (.fork (.fork (.fork (leaf 118210990497927) (.fork (leaf 66527500738633) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 43433863553039)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 4555249) (leaf 123708011454623))) (.fork (.fork (leaf 132504104607917) (leaf 123709622395033)) (.fork (leaf 16476112489837125755) (leaf 56695539))))) (.fork (.fork (.fork (leaf 127008962797667) (.fork (leaf 54712833) (leaf 137997233135739))) (.fork (.fork (leaf 95118829920301) (leaf 1158785629216065251710269030484)) (.fork (leaf 100615985504407) (leaf 42280214599)))) (.fork (.fork (.fork (leaf 4440541) (leaf 92919001391241)) (.fork (leaf 1025081454921766890906921844766) (leaf 141303956250849))) (.fork (.fork (leaf 128107668971721) (leaf 16223858129850556443)) (.fork (leaf 138004750229731) (leaf 4522393))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (.fork (leaf 124801482776643) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 931005867666333557035696324664) (leaf 4456951)) (.fork (leaf 127004935774343) (leaf 478275953455)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 132506789388489) (leaf 55974555))) (.fork (.fork (leaf 101717107974297) (leaf 43891023967)) (.fork (leaf 95118293082253) (leaf 441898509007))))) (.fork (.fork (.fork (leaf 57809787) (.fork (leaf 39058595863) (leaf 78624276406403))) (.fork (.fork (leaf 4506059) (leaf 466060649233)) (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)))) (.fork (.fork (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)) (.fork (leaf 451026428647) (leaf 1148880900271092483464258715728))) (.fork (.fork (leaf 4473337) (leaf 1049828770395719859609753681960)) (.fork (leaf 58384753) (leaf 841863304062557166928214507588)))))) (.fork (.fork (.fork (.fork (leaf 139105067032699) (.fork (leaf 124807791796355) (leaf 65427989127267))) (.fork (.fork (leaf 50064736314) (leaf 85222151577731)) (.fork (leaf 55237185) (leaf 40266702889)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 109411541508227) (leaf 57072417))) (.fork (.fork (leaf 131403384938543) (leaf 136904835670185)) (.fork (leaf 56154801) (leaf 45099130993))))) (.fork (.fork (.fork (leaf 123710025179345) (.fork (leaf 443375084243) (leaf 57990033))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4522453)) (.fork (leaf 53286355050) (leaf 55630449)))) (.fork (.fork (.fork (leaf 1084509830141125496230477217846) (leaf 5218508)) (.fork (leaf 66524279136309) (leaf 4489713))) (.fork (.fork (leaf 123705863954585) (leaf 97318390276241)) (.fork (leaf 67626072694811) (leaf 1267728283084220674327277469824)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 61029808201775) (leaf 1218209169838954549289179250796))) (.fork (.fork (leaf 127008827564131) (leaf 4538849)) (.fork (leaf 4325753) (leaf 103915728511021)))) (.fork (.fork (leaf 4440571) (.fork (leaf 121510330671253) (leaf 454113813233))) (.fork (.fork (leaf 42334217674757) (leaf 625)) (.fork (leaf 767577834835439091427274276902) (leaf 1178586625400023222798062420060))))) (.fork (.fork (.fork (leaf 92919001325703) (.fork (leaf 67627817787491) (leaf 822053844696854088489839919116))) (.fork (.fork (leaf 141304224686305) (leaf 62126769446957)) (.fork (leaf 4424089) (leaf 461630923525)))) (.fork (.fork (leaf 445120127705) (.fork (leaf 58219437) (leaf 457335431929))) (.fork (.fork (leaf 649) (leaf 131405666967751)) (.fork (leaf 139104664461493) (leaf 123708011454617)))))) (.fork (.fork (.fork (.fork (leaf 4571571) (.fork (leaf 577) (leaf 4563499))) (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093)))) (.fork (.fork (leaf 133606435217507) (.fork (leaf 990414902064898750246649167888) (leaf 55040553))) (.fork (.fork (leaf 137996964618331) (leaf 1247920940039705221737177874552)) (.fork (leaf 1049843277800703140339202981928) (leaf 138005018534011))))) (.fork (.fork (.fork (leaf 97318389293101) (.fork (leaf 125908377215173) (leaf 4440501))) (.fork (.fork (leaf 69825364418639) (leaf 141304358904033)) (.fork (leaf 62125695688749) (leaf 86322064891931)))) (.fork (.fork (.fork (leaf 1208304440598833875863278780520) (leaf 1010224360840251973481320742936)) (.fork (leaf 26940249612297) (leaf 106115557138605))) (.fork (.fork (leaf 4366867) (leaf 46173003905)) (.fork (leaf 443777786579) (leaf 123710025113807))))))) (.fork (.fork (.fork (.fork (.fork (leaf 58039191) (.fork (leaf 66528037642313) (leaf 643))) (.fork (.fork (leaf 53762445) (leaf 69827109511223)) (.fork (leaf 138005287166179) (leaf 123705863938201)))) (.fork (.fork (leaf 57629541) (.fork (leaf 4588033) (leaf 4506057))) (.fork (.fork (leaf 464584073995) (leaf 29139004465157)) (.fork (leaf 47380054034) (leaf 125909316690019))))) (.fork (.fork (.fork (leaf 54843921) (.fork (leaf 132506252353737) (leaf 137997098901595))) (.fork (.fork (leaf 836910939368709853920291733522) (leaf 62129454243913)) (.fork (leaf 118207768879239) (leaf 633)))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 437468783299)) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 57432909) (leaf 141303419248833)) (.fork (leaf 99517815234611) (leaf 119311441666201)))))) (.fork (.fork (.fork (.fork (leaf 89619258433539) (.fork (leaf 51129505521691) (leaf 1129071441495734758279226654792))) (.fork (.fork (leaf 62129856897071) (leaf 4309321)) (.fork (leaf 132507057823917) (leaf 87421711769627)))) (.fork (.fork (leaf 56515293) (.fork (leaf 1188490447982663666200514658400) (leaf 54499815))) (.fork (.fork (leaf 931005867666333557036501762104) (leaf 127005338427527)) (.fork (leaf 7129) (leaf 85218258296859))))) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 458677773053) (leaf 106115288703129))) (.fork (.fork (leaf 980510172086854270676569718796) (leaf 473711993635)) (.fork (leaf 138003542139035) (leaf 56924943)))) (.fork (.fork (.fork (leaf 4489665) (leaf 4407779)) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281878,3961659608259595000986059673645,127596536630518583348,8451416384296620163979120696,8451416384296690532723298362,559878120757257931113495510918467674,147384471653,109803245670,8212023098997335974059544687,4476666848432160529054060122225,4476647504438383016675815592050,36775956595,38923702388,40534511733,43219193974,45366939767,49125494904,51273240697,51810177146,52884050043,53420986492,53957922941,54494859390,55568732287,56105668736,56642605185,57179541634,57716478083,58253414532,59327287429,59864223878,62548906119,64159715464,64696651913,66844397707,68992143500,170744811661,7933077041267435314578821262,7959673704446862335775182991,1901354979473,1907260625042,127989809984170758292,15624128417435807,15575371702440096,1038482444534174224814243,8451416384314775299976958143,303476245283290184458277060,1761687081161,120541450443,146312696013,150605435086,148996395215,145238757584,133428187346,147384996052,54766538966,281811264703101614960239757234191732951,36347989616469660874584916725633242,129132171485,117857095903,133426352352,114098213089,4375833734901535458081057751378220388588,118260847290719539438,103009051139467647226095,121467608145554378997,281815159004974887521045105129060307191,121503834853592469753,2003742097826675095729134933089820612137210,252573684006177816238196290913606439163,8153984033592630577723019518,4482700129461215894136961126892461297920,8560440773122258826367439109,281815158975264327168581929053797486854,148461097223,150606221577,1840079802634,328339924373105307060460657119346495763,15324652449206554,1797660381469,1803565961502,15320253865824543,1031704150026294503215401,145237709101,1798198038831,1798735696181,150605697334,148997968183,126769088193474859321,567164715057864448183450861143331132,1846523040061,1852428620094,1852427899199,121503641340619854144,1834710438209,15223485031092559,25151980588367353846827924534792528,14682453367886162,145239019859,281811021314183953288591506789509632340,337644682622688423273093138116352282967,121467801659600867672,15421421283807578,148459786592,744514928639442165427915797643880244210235125192622854539089357240342253926,123125328636371276135,15131114779873643,69235813989854400959545846600045,119089606531404501358,126764729727234609519,38682501290526603175637321275183071092642165,4721985020816235739213540194724495855993,32129357318943664109058115315831162,88066000847858773580431274631656733483131696583035,70581075010332554258768285503871,1051739546661867618931075,567179788214572678761046820105851275,309730488805481682230601140518833459601,51686558983757470423317488720398697104027657760684643088953557293327978901,148995608982,15025548778312091,148458738082,114098475427,673538884179569152825198728789557203114784662812889512,147386438057,69927305056287634861903425376683,122296565148254540205,135573836207,84776730019711454914702035512877163176652828840368,2480200796973531156505081623451978341251726635536820,127161046494980149686,1051739115552189626388919,8398524109233535368553402808,8345329897430965788102201785,8015285767888661174575796666,126372767029025149371,8371927150906203168004215228,8121673306050084797419721149,8148270264377416997968908734,27585295333006009325259093646643647,4692738435204877347167925724912043528645,1051738754028333201691087,128386126751916298706,8451413137669663191098036693,45110495644783211040979675639321047,1041729071504341245628892,121503834854666342878,39025891611976700758224191554064863,319034273459795795980923271567020921313,126764681347112178146,123918058929422537188,4971874301383395579727426818533,124314230557874655718,8451413137669733559842214376,2003697564956783609333285298237214123528681,121936281575574475242,150607008235,127161042247548441068,3367337155829698736964179202541,68800059097207241285037682954735,4736606528769869814110629977566932472311,297762730957926503398663511738413781498,69235813985132034476676201386492,15527371394191871]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 22144508791371439388055975663944057356220816492764009921406846474742481030546401429281653696811588437604545815243354945488018203493463018945434595773205788367562251462444907873157640098201178874520350722575384803929192775280997439447709012432387076459165811619227392127704134793997752698181791750733900162745579881485353605555854008246922937934319979652226479167213833250066446778632193263928145924708253374658458311477087039479019474384263235710052879048163394459278656353705625186743011387039928872789699984524831395061059721527184979933530072489113701734342121562873564067810682001216046170493521878549295769897597425549866995184900596331789906074372121356221184373812960384469850538816112257993732773021287886392596556415699610411542887845894229218962947522233180640157004586455866265367188680042115090262028477209926659960500649228599281644244174457779084294782124590916236076077414180467553880742668165939599333170422683830357764270098740643123418673889363421412736881659786569774390190602741470028436317261055468055149430025935974288438359255466589597742252818129778476338304889279029395857416513422028741550930844832328102526274523854289971077577984691785711350905660568763416420052771180256226446787522292992863271148752389438753487217969317032582145969904783882310728357865981642030959830951055439337411123410006460132951356226909451528313051792555891833146496974011748716805379519909329136925580906388986586460703278358671112097488715425710335302789965131289681613985275735464326206372118968126282717823154940624978825269407059996669132987542754106044943764768923531034729808264302115133250383161763157752479842216277417880118605290697495459075263403894796781020113228139147694314635055314744012423339049890906189405528026791739693500202763996199493489359565946813816461595255448449070902012547508187275566960992186689114936686731953960867222001782280032535413182611044358304212224306865411564511877486456983424672421035374290988134307164142629811517788812007462528990826232850666005073653140141698879514809844348533398908580770723314796634421902209988701240467438841768097182383467253393532295704669503403316364844699868513150540413578517103997808518109555288674130069594809067118303626883513106217593163689566284874567404922627186630307811078701426445705663297397450232803463765001941787529169075529068770037757423689147528910873873103320706459653104418124514339591276539455762535005173682225143640077859403464844002217101239633471089775140379534573354797389442976610874780800745737742288147474977594752855370299917407173220220633237117533031977790188908758743457708354994839131687413676037736698887657248495222753724420434087774192643773505750980621405002896990730854303866556516269592549931877192791315510310504766838218743706099792513194054982822155767166395363056234372651736444924861029764146721778174203702853772032701350012523986107412212430708080525748283429000464097501590516369239052781664603170538734719305634835129140392553400684173981573610705555233194622022573522416144122887791027118403846465073420582413138769427763425965985402040864223810610955003391809763749046628802539436537851804828652567887378109701617701831725025070669100052917908845137226045019647088021579811799934800185813985847967006525758995793468136026819613045060725122905807976761095330707319118208236396866765621592611298631330823403382699000687771072927237123973820990093725389318872867417621410697070556465617866246240159408186962033831805794432512551889403258843570764543227239262878319705653716761064444220789286440281011813589247672512950570212745152298)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [8533844405090736984523903488,1870148243969,271180767299596173564473761249782141445,70581075010332608579074835452425,15623750214062605,271179793743935201531046476141237637653,14981562944295447,120674974606304743961,69235813991036703948119510979102,8609089558230368794240012396673985323010888230,4736615763168766612058005986942802563624,120540926506,536111811079938383627946955227894316,133427139117,11374692336923245319910532005471452449430049332,88065510182463744664310256677642258312948668699193,69235815202176403069772645077566,147387617869,2439313500914829728055489241521398810153553,43893531317140859200334999466349139,220668398865741643161789692761472373332,281815078043705989663732045959830704729,15623756119839322,121900248380509000283,46710264414,148457951840,1038482426519775446143595,36347989618887512621907166960292461,1798197318254,122296560900822831727,1845984662169,1038482372476579113144986,1845986103963,1857798705820,271180767448148981820602349381258842785,14808364562631199524194012085828302203164725926,271180036934751020713509114522490376873,1031694024579704590013100,133425566381,66770437136133401640954413290158,36843219267795362675362925625846748806222526,4391787066999383715969717701349749134020,536106215563154927814760926042755784,11169770107251326285539671824260453220454534630787219269902691046099,30506011840789485154589468643824342,64987088914678026340640730747607,3070233959825051595828614075096,8451637450077511537241461468,14836409692426973,8207659807780135383183833690955486638293357291,4575714142308980677426222142188,4833217762395335503453115126510,4991683760158820886944415486703,25151445798269497118827035401327345,128386078372599272182,8156659550091542019687158543,4583190705897477814078399545986852688661,15276268031677209,4479510922226254375991902595284985811748,8345251977951424170941322028,8318655609919902329097786157,8292059241888380487254250286,8265462873856858645410714415,8238866505825336803567178544,14735224557114163,124314375698778886968,123161357585078850361,147385455418,559878120757249813249022404493906754,281811264752620426343080500554430124869,36957532869591254176002578403624722832134984,2177967339659789561440058879420840522781516,4337971620718603565688125330253,148459983697,123918058931033346899,4912455596463784758257938600788,36348613544293647100473241506714454,303467979844908465599124315,69235813991036703948121926898524,8451637449356935600889205597,4437010450196026847613479064414,36347989611633514874268630997570399,244591987919657472651088183427325137760,27585869709377320450984302746440547,30506536735829361033118351235912548,40891873363221060489675868710015846,34400759437766595860423767918646119,244591987909763624186065901632049550184,36348603640773775629367404450026345,36347989618887069809970804555551594,36348613544294089912409603643020139,147559967345088445418711492992441455475,38620193939783666787487944146785141,3961659608259324778411347678070,2614616411533125878225601500023,4912437462133768681051288769400,321692972949234104031969997296585806713,4595523601084369933857034867578,236621000826574076888484617188686304124,3248480404358026903089244672893,5070913132336882697309109883774,3307908780684086572791647114111,3723878398533908756916214698880,3723869935610413541557664486273,4991683760158784831759117456258,4991683760158820886948710454147,3070233958939589854893708088196,288462110706147077643479683010251002757,3723878398533908756920509666183,4516285765982939033117443494792,4516285765982812925730270483337,4654951975344502349295367426954,4635142517454610866996138087307,4635142516864261006841076126604,4991675297235325671585865274253,3723878398533872701730916668302,4338039320564501984921908876175,4833208089955706870690890388368,327010534009101211001715308070612407185,3961620920271913868842934473618,3961659608259595000986596545427,3961659608259595000986596676500,3961659605898141536976525071253,4575694797429831507103957062550,5070913132336882697304813867927,4912455596463820795857493037976,4912455596463820787054957564825,4912455596463820795857494086554,4912455596463820795851050587035,3367337155829644687171580990364,27585315112239720600590357585597341,27585275498158020602459598824805278,24442929023264137740714336674593275479185658783,8041882135920183016419333024,1810011362209,1810548298658,1834173502371,1869611307940,1881960846245,1894310384550,44947780779418154409083135273931687,44785719597174923942692205560665000,44947978874004137306083783570953129,43812421430149504133847051557016490,44786076203709068153779755927016363,44461557650050641426996599906440108,4736722380576216223084564762222084166573,43486734183713736334517103643923374,38803245693227757678421519636638503999542191,4736724327786593931330864671223300690864,146312172465,146312631218,146312958899,44217812128272677170821682524656565,44217990394058842542234905365320631,44218069622222537542325996582736825,44218049870799285927118155486925755,44218168734806821381909232891007933,4331965884616519511943952929877265585088,139865985985,139866051522,42269433000960491897992718200411076,138792244165,145238496198,145238889415,145239282632,145240069065,43893095480028267547037878207058891,43893293574614250444038526504080333,43893333193531506056603218662593487,43893650181148394655126076870431697,45515886342906384077954306606961619,45516064608692549449367529447625685,45516143836856244449458620665041879,352930397687941382494108986418724279257,144158528474,44542132587345121000604190248211420,44542588175880964269109152603313118,44542568424457712653901311507502048,148458935265,148459656162,148459852771,148460835812,148461032421,44867027501375695995801217406473191,44867086978116139380684467528078313,148996068330,148998231019,45029366006368604359283886634177516,142013141997,142013273070,547221897164575450549104420306555887,125503519517135868913,125539552712201343987,126296249811261002741,126332283006326477814,69235813992955435547764557419513,304718471399322705080992301718205494889761838075,304718493177394188021058799077458829039626195965,123125328637445149695]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 20945818897971457212627615758359612791959923681711708601473117187707103515365406118704372380596848009517556968651574024980239353434027867646960969533537318930803965365828198670365523591166125684338401104840818662824373218779984255531723218178496502390422012192961022941120112074083995362547335442774149267728425231668977357622430328063672627534513873113121664717834573341282455380400675422108928356907150933817074425215134646165940331777185504826454605990544407857237739435794380715270517264382223985584534522612872915007950620397059097796854635593202919643222130154281341302485771339971394411149791399474618686872442391203306258737390074891405335451951313317028861018209764039437769662926793001146502887711011641097674771512621836506683211264283444432959892041870034681607888616719391503520025608018526557418404571205932120576082899267977941588057108634257854604714111475924155950561675290092762982904911897727629727321203704741552902825587158443197751725056000101052464385196917767694899980573104374552102665260293565681528637177579205894468765036018054377645509857259764974746593608548985799349341949765843080813114043983763966622517149003886918200491749452776428626981619148256448007572760457876117818841968476776426149284681003448147115137071371811148755126661474692340791430866870692801678492380100346125380812442454733998253438332808308226234706130144183568897708276927942708604400613431358565355327595975252119633293398356726680142617692992956230737221490054192114273722996471112102302409506477533430378467352837762177860477260059357437431457311307412668226140374730547153831703001860613359927033711191334305902862264342775207361333259869186259510294782304671993458248100031201458427416412332184112455891370467018860037163829033270336572956342087303208617946048954465810352056711267531464176226035345767728583804806582948201505087645752398719726959361411962057440495574253670070730260518814460587802695595309110887852342000009450513992003200201031479921578770810661205647734551220577725400025415074978939842615235878273277356357003829504223802639783115571522648266497137990763056846394266936033767588295350095688676661569810355919720506391519854522365761113373441583510093127311455597304004787754994128857311472048594904190584471993436247560935120310360791966368546699548388863667110432051788773401866034775679048004838639574283114468819159730616619531142786826333633207932745067951935617838256567841746286274657881943578401432268326798689621917165564717787435790766055745198913926177251750504734541239332255726278351934960778046522528282702293247590369926631124492818876569232374534321541131032887307605960142033986723187555756190312466062597007198322255162028519163401882351769844487539175207383192816732149257934303985270853927494347790448286273478240433794206038044210594260142487610421744691377783858887098086060531416623504107036501729344867367048891532830819513910531909964192498872541610839677229808997491254156399186295755716549277060331285863176785919661819651675079652804736846105470255576759993465090721209810443064575727674795550972767085370404256253748652316001749539255018030823460363825094736389134531253482511926876112484161156563578583544874452774057720148132110397277533589008240851776529064692290703668425085537767539675989019705929385111653709030873138625842070781820513374826188158913542586742117967253315870461788135969323408030934877188894842456494034505195061776605352948335961879844383784235109166691145647365531993896917523786146011386727587811512672813720439720404742809604467013462432598549812945459006261052690464213531116909802311709216436331163073569425417485247945794834807098439133623249297195855989790320747309595305453759596235010195478259363620699374778)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [36962998660951939142250800645802330245305346,124314472455802131459,558093268712135992523297119877665797,127989809983096886278,8615846824533484254498001927,123125280256248845322,20317609429279782824984797140168555650170157558516519949,36843219267795729181776880734129774940722193,36843219267795768795858137866298572786439189,554523564621892117937061686239761431,554523564621893003380777224298435609,124710789224084608028,125539504332078912542,4586521565243464228630873813984763253793,125539552713275216931,4601143073207005451210001295472451392550,4586521565253371375722615702271308928041,127125013299914675243,127989761602974454828,8533633080181671171888518190,119053577583770801200,119089610778836276274,4391782442639704644331782232165142598708,7991968198422224904444122166,66314175143901789397270967456825,120711007801370219580,543652193074331871110774166021542974,4480842665706300445919923415261466694720,36472992052585609469737219363277668569781316,3049092192575986951805936803254530428998726,2967424424514961720574726897470906058249289,3010980567480841843898038847222172389315660,4476666850645913948481252332622,4476665639506340921022762554448,362231181011123784804736582377740342355,372865004977403111787967038859983098966,367548092994263448296351810618861720665,304413576891686010984105447355374998623,38620203875944978200125131056845921,34401264526975211570229864595395683,34401264526975211570229864594412645,281815159004980933183323050757121479783,34401264523347696187571036261454952,34400789154372610601545474997752938,38782482959815263049639263740990572,40080557174451331428278888808518765,36348613544294975356125141701497967,36348613544294975410179333151954033,38782482959815115313539482408293491,36835133924361464179374987161998453,40729594281769217737377141439009910,36348603679460730076663035773031544,34401254644007079032566122948039803,220661827365028850651958753277446886525,271180036934749811787599425701745005696,3005544026357473576047363135114132470994050,3049100169323353699370675084865398802060420,2983765954874533514385707160238499305460870,2940209811908653391062395210487232974394504,362234994638955640049776236956856423565,2967429742643968674291387691840130201851024,2967432401262328468139465179081774431310995,2836744687442572381413774947629590805648534,372868818605234967033006693439099180185,169496124042916973231889784417352586395,271180767448147772599634829572731311260,88065688626536958410237262300772928968253761655966,128285187791122649653792648338373579936,10750184348445281331092560629594995633027028129,10036511483484046948331575524453197136712701091,84776730019711454914702050021020106358311085151397,6309394407196956838783873134814294080081501191489824595819526034822310,1050918240641103760443818902854435432830125,15659832777078005272823424329454769,34400878286055439148925267734697140,6183161699317007378524621246236844685546866389237304326996909158079142069802171,227086119733431081043026706532738279363823657967017482119686233153317497836761,4393631044447306821267556670860109386970,69909253375505328485190044751069,8533844406189608695457748191,1372732979283310111583281188133386257158701094367513692023657704,69691375927705657841269740213482,362234264541587750314951799998160934124,271180036964486970131713954655714940141,8207183557138646914501285102,4391781874504449933250191764765804696822,304843548426009376578155783296463273353378895097,1051738321682768973370625,8424816769656296485252338947,4601143073207005451210001302069521159432,69909257002875334939249959605514,8615847119681389467405227275,68344497162750221343874805241102,220668398816215579109637179361285018896,37676166691609778661589943282410315285894420,565232676908339335781865885956937008,36711272118320581805234073710489597460452661,64551319513739737081937863480630,294727666776302586976084801577652493384224445751,281816538684202956434923952141796218169,8315993670693051880072975679,8534839054684247048303482179,536331471165347983835383557687186757,168648742820457197053998077448519374400469300837639505679689,1017796322570415821774348220733730021187127873902843210,8533626586927744031986619723,72352404875991699720210804913829025882222205539660,34481918767396380456047135513384269,985574056089770304439594369315493324264786,294727530658701897982952570887045653203412686165,294816733641491566231334141961774197990431495510,2415139797050136243967188536940487385376172139451736,70580908382810644895949970019675,2529137504543196915683250124706406476207666854204770,40242836246231324307301269463536996,559878120758468183801602772959040874,366887455121130308600791643515655132524,36472992052585668895694808339989382037312882,559878120776602071095822210579633523,310829153308637478271611859728355493577886176631,297767842768886324823196557418796848504,8425041082045989695397926265,8424816769656296485252339066,8478009210553350222332925309,1041729107541934894617984,1048517509358860717888897,69909257002875335211928843457923,576495772315336434556851234006439300,8507248038050211569595913607,8507248038050141200851735945,38803245693227757678420338630653635521320331,92122550822068952294344057140733155066450121626527893593480738155632012,308768000409546273543840592496211931698878584208,69909260629505039838295317288339,36348613544293647100473243922863508,319035490701483669138737974957604607381,36348613544294089912407404619765144,570911811031784087508575155484431769,5437342174301557785908100208026,225978901399467791160198382917081765275,570911811031784087796875900380321183,129130599840,38803245692984348953718776105847593370555811,36429406459387691340590630189340068,2967432401262328474184094277154920304842149,2967432401262328474184832146917868686906790,1484768754816504719981794061443102171998978525548221864,570911811031785120832488057880516011,570911811031784087796805531636143535,33183814861547495634986932841485744,8533845291507447745933612477,70581019604872646338391249360319,4763902791749539125270043694528,6277823161833999750086871006319243834236730330175906420166,3971621166606895749334604191175,4209305654149688762115236042184,317868653718875396469029431593271702896078853580,36347989610424589072672802137445837,123917962174010103246,281815159004980933183323050761953777103,45435133085421273002836420635661776,220668398984575424452448896747565356498,38803229741518044597930287319503132826179027,317876058045839864891368178683899636210820617684,169727697498517826553890028911742501580860775119170304054758,300704261040337002625323026223789403056925414887,64551319513739737081937863480808,2480176932105460650373977924332829638355048286230001,120309333018770789116161411038318925300,536106195756114299248672129610257910,1048517509090578805069303,359574915797101804759550279690024588792,2571161921347864779479461069823598112243943744345599]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 80404575677959866553026594051728336795008120782474988852186874630789579503001326273276735816844006836635531262733560981220562866447299924494536292500691863718015720471139279746754986754533422029712533088843009115994097134026726309006577500425820149102302867781888408800821133634519077758879924955960831505748589260664288906337928432183067528570879902143286297946991907232107040545753712380209657330654281388160962978891954675225399566628978804239271319764615709890634383173280789413384318127131354862768444474695764740245601730022008457489419795826138141383860553274655961247414754944111770380582015559398785426890016923143515052053472165636581637155540351802578920380984356837925424241411115525621982885033375271910962760062321441668732677217390553708568787557393564426964667328461489872857235778406910363942890872990322151231747999131704717839209222733510716615754432962246944866817925449787534872696328759373053155492582645025541140412805589295414695225010538020156015629539854484962680004047209510570082700178480784847372905031611225461932226850308575980916502248254800680626206174275476755132579393569044378468747917361308165388693577943778494203469447578373798316243619991424195724264075931540701449389292125748566229805460795276946063680843800422744890494125563259185981199403486563637721239353742877126173380671029312459159233615821263276147485895004429847234637026681492288418130580797427002275785583015918100131906691420149371481601218565106390531227879379584757751058664759005261295001782850719457838226149509448926012433114981876959653972667710494916177955582716813852398473856438284720175319296325883906187119368052470586917651412703991486659229659397297986222424138422848203664712032660131900390901629098710447807811138425708301554946024042650573569300190445946746128492219343185333778720054661293675049336631966292527122215718409807989123962623473684740653323732608230348676019819299751150858764924097189058831158806445763390159557372280312609981920444052384493702460450280895577799671471386508855438517681593415380048466310475223727701763450016632700194535212570567557501361402791176231854352018392638836242891243264874686307279994386334681892822453680234176818242739795347756087448334965010208636428596215965055719676277862188264754303222267751992169659636711705510392861210971223239595773101335839464105269015523987232791946268842778776200802237117931016520332962525743288725568842191906695925523147036889477746468994481648312924410307989388927419589640910863074592082377172198825084941375482241316239485421202383567597972662995627029803519863039486770916635568399704781505963506578040479280905905912439827798194258245448218128067188545653291668277691946467576051277964334146702873089492705470902408304764515073462868432656576852068536248341892673986612492457245277681670373987839950349554965117875528565850303109195508972157352479038603705916644145709212173172361359385467808347257366540471213377678475997777276453617735711705553527584163751867031259875666015295522951227876283648206501689751668361991712624051838498219614659652217753122560418979279094577517720518867493215296817354710329951161679443341379376249312786650180937100495848008672095255106528141440844813013587283403965684746790301980754303999935095376989700624809617436384583781107558100734376247368529932990153044570451223027454067434332151696538535775816844495848107051005840485090659694923694216704875587051534721248908906311757604231913487885285852039587202324216560740208601556006842073742744335697395469542)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [313862054662939795986257278021062068255519806977,9634907499821318967447870773651137788180698630,15659812962783526569066485392840199,271180767418438420582623331999615292938,34400759437766595860423767918614029,34400759437766891080393138379134479,4199311454657918706149969073680,300704130373903650740699571585753365428010325523,2967429076082324603288062675563905038325270,36429030089346940816746071636842007,35536663516926800410136914683991581,749675166968842630809216709248704978763854421934601258613097708141458593311,302755973175350010536819278022345731182902220322,2221506862812869276928591581545175930639909,8589250751613829999698679346,1050918240397665323968698072262045245642295,6106192650954706691718751085419825911500346727732819891775,359574915797112685091926811352596944457,8615833542823565050775148107,302790409756201349773060059964295500717082383949,2529435344557651205417678301066281550817191323080272,36722161153980922197639522189756775942428244,128285187791122649653810645145770759765,308768962960540679214244077505392085062929716837,123125231877737223782,78929697489089446493212785301772275419844631598698,27842332565786451199978296286047777527435523287016387775440009510205444751774606806644491916914,314834761338691853084510382245084911214282151544,11245428567147088902752349559002618563362998512945902422681127589505,167569943760169691355381004410813752093386908653055734027906,20721134053108009951974941754012283573166836138152924809,8451637450077722649916708498,27475666090228457851372769959344136185213123405651560882758073097420451336305590617746947806876,40242687687381391082118141999290013,19784816082871082275365595778483364036021860557417191070,69909260629505039908664060516001,11419293828651806340417814676939904665444062882,11107083394542825270492648940867876836627977892,281815159094112616011870430549858424487,69235817621356081910089396623022,70580937397474190655024633321140,8533844848983805534307718838,70580937397621764607614309734076,36348603640773332817431042313721533,271177359656683338692977124710313367230,128286294176830642662407670794893905450993827119990518701772834440859088818740348635869473888224311424535598863,11010172394684004367882069161307146217317090865445507012374,8832129678652614258888119817047789031479514903,2221512845718262144488152022644055622817561,37484091780545179706202213289531162,34400957516636542976307060436866859,3675256192697079596,32453915544714886650755825289893677,82219369828668941807865597181418435359207937021778,13364714111732348604591701054101844184423554263557134718804,3022556588649360145123409962927964867808025240133952735119499526583023011108900092476682060332785269651884640512215959265330319169381,128285918017291921441741362632306431887,8775374682673056485587170110625937509385313033455632384663861595305944333664623264230344504695428852093489808012318675,9233602980593028737465075579219059800191211479,306680904330291400209729564438331842807954773977,1948801842997032242056785928549385740374174033678409205024864613099762808787784654358406783569583642595,2513356829225651000943386245091162480459826290595816,20185907669395317475012784219724102091681090396104005610,93308694680257766873753350996347017900492493416875663420016802473809908,93319692908921474404972551563951430813726235664135800998740866344523770,420274534273186605013393978776406902370164532807845281628423077447173055226324583553023]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2955642955419682224085672215300301922621529757421663334092912672847924618745662256345730303500700299036902246797504356633553670495921412819020266037109507243848403972579214480598974234704379483492209265948711919895350290627229354657044721328293393140203646421469836354242067464227900629494638215209393274325652798584558993649104389665346689924489123972272710520528494469221049744733958667673624206737764937512154768738350460932055805005344262617415186122053208394891991874688141116604145778719514582943249261880102906143780268330822207143480268707153903171644770812066137810453116586907615752212143002199495683416166225243273166352794572450702342126660908341074427864755536908853973016985847306503393945114140969891377239008690119843540367849160292585159112860149941379677718133248566273397209557083034541905120258322847699559322310774163161629009489812034597944212548002755234093235973224517923419970502680446734421504756263585888637613162714469201750748128399161062710647032752197794064767561248615569722296487361163269793055129994372796061898130921624452649116524519476107708037901253631098944129929198365949908863483401269338023621834748358620170472072102656072883481596855499759341829223040682795749519881167750598707784266519997893430919405396866737163822405752560242502794114859519748817488946729808981698960638567170490972452157152523985226679442030222874281061808936666368906402762243548450655527112508208805305645128187811092319003179429566961766430885483065988350067258538070419193975284241883682305958290251959746633785616147806147947325608742407393004254507968963546010359464105008795380845604855382949693482087348047265649466619546390807665923860065901037200204124582744907673138853142677564011206107635470792553774366431253128267010436451836744676779056657322815453740939441650743753035762217076477460212713536128629989638310139558946287562455052047600336864061435849748680094297699017723661762520810296588236783075648250645909775607011054107369422597224969922820209981934892462306689495764882607914139008379009055745889981461006756879069694472912674741407690369284328179759061729276422402364930595607251958761726525315744827834483029010645785896036139542103593927276318350195617410743442770200966706701253911287535825461828200067173117780938116911883759797033972888018560631907238136159005686879747360346558000051658542367910504081070042855317436251684691992333912616318033749866835321438486741185106964329187835218438137763761660915118780243194694534635275801121581731123465022939560511385799324468165447240572008167726406952846993547883332423752464440067170820728275609448044695989915265561960010770315000550479843418744882053766240330807780368819159280814909477923315057410163311201729231048087090989786784710658432951403834338928124590116220185647159990562452957027019432601586650925929664620881144233027829241010199850379460257187129038342961085170771836217541406164761530671402934288689742862737430900706188776363064635662903812298002698620813608213354915386591032622297513699745277743381615756393728769605280983118084424411750673693935415664615110086152)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4511928703728337118676194852062971926783,120309333018770788968587458448642513153,15659812962783526569066483245357315,673534500031469085286045786168582667886598875471681798,70525527829329400624911123579345388131794134243604,8507037007568299095548762413,2221526136619016140598567471888444362070318,15659812962783526569062085198846267,1017796322570415821774185911929627829851608266529937725,14686197878267918539238226717284670,4480842665567651161519960793686439205183,8507037006991741588369578486,578199712603116866558250497722915319,4736724327786591513478630894235364530680,32535520577498810613205968817756665,362234426592839871549865009257445628410,1040427758363169056527750053056441887431274785477975980555437724813577937313188209639869553595925760299955407395323,8615837084598515163938789884,37212286064288032692953225855205247503407615]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10930502603014588094298067171311226765107635648608317707165502567038628446748753981175962057109920934564644605137057770663300364134441256800361910388452927793604380193228518672686522577346178172727473838289024392949392647018990917657270897189426756825328477618458516870095386140750192026565703687092272496298289333246847106377852516397943157872995414085072204507448182455828072261824458619511353920915991719376884652699984167993952461161978921869791805325552618652641969249848872232538692735417643026356276771688698721031945445830467461982228139464022386268813558322771490151255268426467877083975900123602651939145631041341646084645267883857316707693003906359389278111877346326707113579243652925685847786347200799055296033427353284251356548901824878220000980976921209126562447306917652733772962505586313824585884481586925044375345965261682304537813315608255348190872509777241146162259404050680637450288396117647629299419961099260611763812631495825674609556298471377250302967131690982478073037689777442304610955532703390872980910718413436051769618197586898074251707085326889534859255780795528879236028942495191522030289781353784640262336551614992133427133546761749557401719769795311190371603272186449331066574546787529467802248180810344572539590595173249323784484968000758843621825593273810229527729956269813412387773883320994420325611808876356934236592297254583526686801110778245866166118639161115249193059843998786515484832882370581909432254625203581608651917450304389827909834075182573136634572697728515659852763472997728857905448689374879310171431352609282887172303653983179432368685501106370732165141451465540031746955509230087272638636248046893001187360837136485887286077040273364516878920694099678210675326824233363794658198769547865250910684896042720173773508327004765546842435221807818562517612710531719556694213426861644256902214169277379796949720702110671243635005896566698380598145138279956043440996043130210071375111094765264235079836759694363884510755277107906756543532416636806083910056338285586940032169040207343386456522959828480244062462369300327909245085135448116719767874684770672471614316068425310164512664475144699749793614602793397901777946479865111761591536575823107665446997858698414946146799758718038732838999333790262601398718976957701258512425637770296033362331857225872465961405944665295654975350017355254009397208186498404579222415173828726439833125984535857364916201039922917651299613182571223695720975371929121242779235448077213242181731421990556245772011309126287461320262193568063343182956501930121278515608078275264326957772528279902541171556969659840912867936760679614984502420705245007164009826677123117097573195592329870329646672750687407137111399932192450735859886509753868238581996650743598260850746173653339614431713792983145812781190925578191165990980240326460131204169504043339630961249932042216)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1050648615683400778301620108393380505812678255180297683835296274519130854141506806345105750805312478459503524813313,1057562725047086943324526739270328314021272264604283777534658539139321677511444213602662880656557237521229541382660,559878120757253355600389289494288905,4453598765664889211439053914544022592021,128656660600579386656065489879754937849982883670545464980873243763299217587311029620471931132180565308662192687,4601143073355558255924246935057416067633,570896480361783624690214555511233076,2497266305552110165917420495691206671010538245429815,36348613619248818948144110744541752,36348544258338844324355649970379323,1071090330323868324579932054238123870476589683965575559886747622129447751969196807361826938701918430515035094751809,8139956759090802882737732102197929278317420742223824412497618867096974267920654111418809522434678053990058744732555846,32454083909400065099852209962850888,334986226591504511008185324701949401694,1484768754816504719983741172768680247706303097623517792,32453915531416259787036347383126627,26611551490636024402067829471451748,36429743221399931334621433250716276,34401264523347696187571032771795592,1631358829650352800327723979126577397204865651989125829,249909548930010604531152761171725687530,297767842471780715394705291442469247729,362233209648263652449639572422368467711,309093609748278270759329678776268745762389089834724534805886503750456770560296210186642214514178411851167264638343994,319035490404374433523227863207229004603,297767842154857184857697456816582466364,1312278362847324381236884788419064780299069,309093609748278270759329678782734069311807629980317328555032695466142574491963403420896293240267377005899546221452099,69909253371225737901085396867909,90989004122527888791344183013264885447252287527751,218001829662727834747757170540064906056,1785882288252054406883970969004665204742986,4209305655330424498022870948683,4497463289525850683088151595007150005068,559173249695302591534045421610948738508416489580156469814270605805185021321418675017201469227319809871776295875033838794152872,37971156862689663694346002826566573,3610494811023095612880493044047410152562397369694804715336707213670713513832104361175965498327792171472091176643903607374653518450280755265442161673721656580185494420056090423172079,1434942610110266769149414432553621527815626640775335447751459867867564911220231646753385098678703282632371692686486497688339092887309957843853402609654783]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 6848937202536261768003404549082829260084468997325082407231982604093687063263337838744153412244649390075842618110828199858963605294677394744788233704323729204717978506152090505586723617825671670720349058666429207791743788294400601305898810701694139008883356601020572414342323752221843404143831607245166788008054127174438373091311197332036889967012141773104420452422135149317147792497276986049968533310701081837651603123500048866374155844573102711379444950126630874813150857941752410276236730439659108009085140119784952459992710352339496268457882278944118301785617013044449424803561960251666424454302168094128979478490716447775382037596178184343778553333689685487225204848830865136548727204131278745075446937920987475338535842383908509410841657890940948665344510191998764822297442086816664402521165080176921326718755367633372379078215494849208685822185194657237971639712427388345737970366321463852840395586576944784341115580273852793591518331031333617328150427778340267667604329763570034888598332775467929317179788913410004158124414869993658421469326736259038550435395454464913081833307900601817283258337698684721494428230150438833637636124018593504343731726676212299661331550192201901056165386596859831370349191478326922691875469168021574287500729034942526935853509265694438136292269662804198371037948971332335282913370056419434589784309901985590918885821894107650359002939597292378107749130125327082447821286914767922314432654607113888385855782976207081311177329740568094516402995442338959951288947995598349700233316253501054094626069249343130158699042309300683301988516177726522753346081133823574652127611567612082303787123047017485808943723700703613472014500676849735244086660800214114775106177698089000509799393914915381753205284960021881798015715586191927128545418160307382920603772227718717093058746743899266545763829982007126911827173440413502814370338412270201074643183974763747046459018090379044409522445533817887308205464755868528920110510039392549796239571539451323232934079808552519860513280214840315464130813220298962457060017080263758840059885859026282253841720203432167485479534304336385452475694358612061327726876909787486597619770332195811786746252603077145568430364990137521562322480713785364257039371075329709743273067288635793717237161558995284861214334412827729775348713484726169004241786770409458889155575488849220541003167726938286321606738349070455024071579835853643587843443447397345525895445415769548427108162080231930538023438339434670957912500318699869165194078658563211157712336165310829818539047012727463911281799577636649576008737552762707503465008444335442730304751980241420130818712576003500456813690603252799727915306922679865325396171515693016060423752137342522312130294559147754642256752676796261058057424577995732260691977197906540419946946655567169447511066910283828303214093002551730665885292525009352164178961546047619574792678706603679096586752737025486942754655798990769295674230201487514744592126752348641490552627901358653862239015485667283724270)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [173989520266925563865369741622539112487727075224626816608875362234375374731341774154764564570757562847299121695215425378395987229,4824324571458805870954524002591654363860915151273344963186436810285759915817934458982961782312615108565613961521013610649923722528,8580824120582029769497996543429207267056737809078052675690503482445037259813293582476202210209392838295778146469911842,368942857983463331987627281093364421298734516626608952717447158745566781259582493764774647267574850332028837027064306852222311715,375035149791834263075568132572194439201793094184807768434374482042815705031616339127899591030987266397184237637086922122354335012,368943106131682348102526690444925674764550707890478017229579260714500588963917001530506807828377070971704607370834241971971792165,366235420883517489841219645343223444585413562309056321355389339249056622843013070258006832822415997164968873766379746296357559590,370973870067805991798506974271202347398903567076544289135221701813583563554594949984881789082847876326756407574175113728682466599,373681555315970850059814019372904577578040712657965985009411623279027529675498881257381764088808950133492141178629609404296699176,294861819739838462502290503202071885714492857641,366235172735298473726320235991662191119597371045187256843257237280122815138678562492274672261613776525293103422609811176608079146,373681307167751833944914610021343324112224521394096920497279521310093721971164373491649603528006729493816370834859674284547218731,379773598976122765032855461500173342015283098952295736214206844607342645743198218854774547291419145558971771444882289554679242028,1071090330323864222717170143529127453818792762905943550900803180450061733959355935884044878726136079284516381891885,8663553843824311616195173447678266665767097513744999976218735000052736707217014121329508642083621442430899475586325806,69610099752657686854724193338500276134526296206386235878864136598551389882279101244852303976645640223773062944265766804783,1037271317131926493130026523026810150096271803774649099479456940397156708114175451996574172735129775887110870506803,8497326630128228440234609530977126093539667277118484987005666234233803721681797158283105141440672910664494800695303479,70980021319674951453297854340834977949922560066981229352882418879909126087958656219658415988064835203336541093972699880760,570911811031785120832593610996784443,34401264547526950503678560564976956,11770990589345520919721498110299158686676892634053702851901,27585315107403574456169878897958208,1631355905219590851800692045249471660308529923434650945,4446990142873217510803502800195,34401353679209779051058353301921092,127005341597066535167705698835137435252609356878344302571782179798940633116527320558661517773941274814342864197,127812653109895040339792707790283769855769747754531537527337811070404829968910467211102164304636039056010091846,20185907669662948196795862633269109125347330957764566344,36707051152466939866779939431479848227413323,69610100987427435173894751233673594702488131720331927089339817579501278209310143847886741332647153678615829354804752260441,536331471165348278983293135086525787,1038482426398829167844700,65442653266986685515460004388190,4199325962653197797241613720927,27720473600272348760135096012297153242654255122919681048270833209248423264,362235157135993127840170233060392803681,4437086614293658086721343987042,69691383182590831029883487755619,34400789154372463027592879684164964,30506536734620435123429530490543461,36348613582981044359705234965568870,10750206131169062305937165808199820430695046503,35536663515717579442617106156461416,9634972838023614073877304019213171301406219625,40891873363220322565869724802784618,362233209648263652449639572424784387435,38944762012251705233224636356894060,1393956766192847453664284018181140706139501,10348721926234308461267340090456555951942278510,2472506591164674526294786343505337443062614201572721,126764632968600558962,69017936546041208619382311558515,4536115777825319220749055139189,362234994638950804198923845641690586487,3054541362014045234644208043032268173385081,4199373110760162767775937895803,10036446154586510140977469816551705776640236927,1017796328190263517451947144930920323470850181652651393,766335835184814420623535175478926284129193178911120770,528804409456555926625603736955886979,8497326630018140506667086098419806690565167103960249869171696046501774544024852680974150918041675339270412908028337547,27585225975720745908779091045031309,39149222196315193482619665715509653485935614775267455086640523747933751211296499677568105326092301896601643265171847037717333988711823,4912451969686253803995791793554,8533844848983805534306934164,40323728127613983951363633636973973,71879657775652450813849499327161869987148656112861840562078202496769987170669618612575762235591609992685634242177382063512,8691662554417304408201620308823217440755441101673607598617081275328336272263120453921805927041497597141730783800696222,1071090330341788469768079270934507781223364355811914077034055711621084090547513552284267425640888673974384974732707,1071090330323864222717170143529127453818792762959870026856058111103955008447029879023447099195195380364498998238632,40242836246231619959664590447877546,281815889647099267244372945255337663915,71879655312726707025409664044109791391094273747254911234582628174320025794013428208495373440053818808343583977820808912306,64987074407568190938702355209651,4391782442501055359931819610590115110324,2221506862813077259319000716537446445882806,123753839210179779646990395374711016855735746408231109618607763312244645640400619894766191829901111727319260610,27478828570935413642587653384545293368904031541211769928971516109919759273252100369342833728967,93546855033423903343151994606576244304616416714184,70296009878328202652421850787582697261979335148251734081284736862116281037626676044509493570248362922097919426600449973712,71879659007115891579729187814191990935547802006257158413866838323637169149696628279023577999340956936939014764999112498642,8774372136760224264712161125908431012898037683718824940052885450322402839395485083530414289225611509648603791449234900,70971833087706938807595054527437854646468918747706184944361506400066714977825304129853346582117503265398672997047513226709,36722161153980922201277072979485267897458134,4671454717468771147471214582872749446962318261896213086689005954983026510472521468329598472648101059817989158378553377354380582361,4393111345978286617377924576900336950753,8665784696443007611333328888143073412555381589362952914075919624602297473670187587663918617646732461998330360354676195,37731171899637729167105444642223575661184204391310155542707135196702099831588898177219194139158443613593018670564,4391787553836647415345817546775918124517,1060869473037234960755548880851182682444204495305916587437380128057275840576961319436574534217584303031691243527654,69691375927707477293315879181803,309096015041242315514020547030625495018226030204658196345549612050783588363225325198554446813666999964543182165876207,1050912258384876733873725645254133971426800,1071212344503995057447341833975056928737709841519284157545592943905739300459942129614939325754008172553255394582001,71879662700903482286524809833576315462877252300252127235067110315214017359238029588513076774594415824446389927841452105206,70581019604872646355987730374135,4762839094584240812177581819114478652394652628089608218865358184760864884022550330852542900953595803057522387138353005191013441016,1393966071032206892333433952576040139660796,2221512845718262144489037520402789209742845,265865153628379812347816240417312316927]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 495328234439576603809484761473422864186997482227765799425077179975359147034558525651723177582649032732398509735106263407695201333147614994165055062925593982932143642681074845145196790492783321055242401700813048675964168909951238183539466476140583366551106844414927212045196205093115539444909679721974765917215018425649476375412304873462965315203136860942025122387630333517387939035830947803442694929563808721482163658087841135583600514641582097207176689308651298896727442554605671148885041285548734859297042989611209580053697020749731301306969405233387575840085484554050434914366057394335777624270710689556155835313564523188606905219498959413445469342854471036673278010525925945036985109457807828220354620387400669627103272524407975595889151006439540076560120090020071317714113820422342037671492262475920261295528483402185298862693543988405445419408541294858509496409371297965302672122740535732361946575104519802127744901815615649493850790709417878764372303938820800001583502701385707621323014166584692263247900205894288068379613144305899883166228038831416421734301180515383944501055783694983018459777234456529249675152775289286860639006998043219340964993847875981390774240669213985104241985200803484312448198860134776423615617258552826156572099619826381222448285117540603808385097034108376440243428754713081941555250424928302671134695299758164460603878578340217771173244556975993705305889629726610357437842688752118113341889203382361115811921750752885145957632045799683157494013987893144071083066952274927346419950483729714213336182572615912790715654099285769663836836647233220340469466037111736492526603746222908407999627427458078125826559501354860589570559565557546847455563306400980200363310263905918397418800308285219594175131487568284044838474677873719675581245453311758773559242641938504930472895625795834387005551252583137107334715132332902750934083064552391041002772264289001852919666761020266165028577588546279420597431339413653083457444751995228301120837000405526762549906937199576379876774954521988106577750309391846421254196015331364563804190054713819270907196242881448517827812746496417756235885495600554659387373897197313601448710296820171140641200565681340408458062609097308520406581538930658943509156482194679791230370441785808852361190536885170110688880584547073135871575368940997525120507425399626571288955442576139951786066743856165418162523623514020755288251698644688864116569183947858869694781062524062085527915754472757072557764112283286069707061578850956248732673605523873257930135860605122244766317377916309056751091229449993256204394941666625002828077368803787436265652979656247180700517727398179501537460711862534529907867997830095646967164007041707076757693538128255519736305974189991845700615277650274711281842995944123341299403763481384020332127636682163723146018373023417958534937641079722227744436273386231840407294356690678266751736471951456199986912328333644056201402061619973309289451577936488066047627322247042973443029050684861479767280901936310472869397504289161767547966627975642690611201084805862752715185062072405565287872811946340648967933066159592689429726755576695782576531979586654777086649993590336860837668845)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [71879662700903629101798948301598840461407734917321877018246614105944687819328016690211437593461099115292936017268441193986,36672844929718195734998007997898243,8832080672674216534359837585255741230600625669,71879655311524106425673281167828665501580949116094079482529242913002483930280459137028869045352474915951125011484586909200,1631361387635002802742304345586505555779840617553239569,673536326551703825074644317341731356261470439222287918,297767842471780714951893359481869803056,1071090330323864222717170143529127453818792762905943550900435381520253920633349932597528804522067581895192317369905,2480176842880688491433218724079969282745594988830258,8207183557138646914501287475,309095563882491048098095475382082377890079425387423847852711761794828687728767818246343614743759783533188380495027764,2472506591164683164654126553410762443638145026203189,8579824580436797480734033622350822680482302721478669338392674038847211891838638816665675902619160186118708768905731638,8262797686615782008771681847,1047341867726860690011216615825842827269658730544367975085049804083086820413866893002146514040203664085711807684152,2472506591164685823110118123242508251261061679914553,309093760201832277336927802509095531816421002373612795851964942391442850146219208675549879042401448953750828993322554,8774371986013095714139762931091652046018446931757026046823584051435884100264112360857395216030208281687385400879980091,36957510937897458979606627454056651093548604,302790409751547023477503668525716193303127498301,4511928703649079937957763043447971880510,37212286064125713933346909993214386425142847,2497266305541217140544584393113713969313226487340608,36957510937897458979606627454056651093548609,37731447119471647975686837940731011911617099979108855736441983707362826262334028795396162541384816828675405225538,35977502373381962296021485218725520428080707,89076085084039157995387972745765061008723927908877915018442587278253641,588838136321855079125816048017294258165735423379203808641319288615678659190380248864644930343604545157396351974973239021641297,367550689291269701597495466811256315485,27585275498158020602459598824316553,30506001939687760614737651921854152,93547390278529263265359369191034427355749378662101,2836744687848180955778478220884900090126183,1057562725076209914086324883749788411348522645720810382064954963299558512067672367005817324137096793711279064850419,323717199973948310004746017587921592747195846742161614227306796517098700322706551595730651912176712868189931103477517243319799617324949503]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 26673921570808215456274877180031690195222129316763473104903548948058643563800649240658781173289857136821554292213579978853868981926465827341926164178128094891007040528272434862569665307731492528337437388128237409484963901725756992010999486014304950908212589737899433912215806430106270504923529696227517924894263011922235790600755799851768397444344639455549882966806810965685802212027390843574812259599707197993139748228498864680019677863498160445183119336650123331250333651987404939438810649441075299457614097830923314491254633191660992734084490091928059465998085739129632222644618291669778346067239980008314840350744017669969598343034123337296545774846850020885558747259769865634044082033058472561494813565669948752150284459483132429469166546321056869146793415348130170033637648178113595542233312705542700051866959303615944792511146852549918238418150123465955199506034189058621644813950751664739004004860253424923708033004934952027981113860992889196269965449515432232325221731649378088745508389225305966099905806079401919373440380670855603022838443950812805058182614162960970575039595287050966871958032395864136745851779077234050200287032172599149128071070667248244222433169150118270692847370250142888244547019206276375254131907695260312822670552241799662850867042899435646226249123092023962179208353083254591503991771102356090881029671395745100852163732535409007753205785490466817432923597724306118936439991055990281593368499623028444703468197757884466211232950322101336412876141414576856080364819598162831592410643485138663574054880168729457296649884181367068404609712406731653677750204437308252381719673366801485483074640620679342039478110459920264424945620119559518399071030104091609745829676056872014445335042852936279766891739126288280648425190766611004077218288329995167806929649260631767022817186952753787058634484506622769038342933468972338395966436489332125807885211810754245117124115307138475715225723973293583949125492840170904752841385125045574267428236946476990585668902760943471785230135030164230219540787891275152325160468790987905447289714756426709968139790561204381343354747322351349956484839053357649528361008543775513793135681757534174684797779423607619052143921552819081566298018569657508005804519386321721359985152297415721767937940979255603060483214553423804736506573131454414732053813067430161683176935974038312681376980095592784500077878247388741870542232847802567682255333601055021921520304235340154839896807717199965881671820875578402320612750307635582207770108015784722259237760097319860176813923438118114579800687837915418817364231645622026228294386702697630389280452778133781661169722380790748203660543805149773347251060183584747713686187880544982260427940513059896543241598961809272790435990029210877997805250500954391712564586823298440566603990250675034523758960648950360926692921427939404427757611567864621592353278498529294090482428265036048660090)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [36348613619257083251618719209005061,294817076648111426968527731741144184293725151242,3961619713264771834852264878091,40242836246231619887554211526123537,24621416663920423534979999540724736159853158418,2221512846935236456656227658968276119855123,40891863462119040783928672781082647,36348613544294089912403003083104280,162028909834271257723021403581508505645824380465534950547481,323717216609966061549480854582127326800466977750227373036901320300422355070978369817606293177477330707267959549591176844955236269318840373,300426055094281035035912200494736580758,32454242386276832561976093020758167,36429624334420296099530252088909976,23238743153941193464983007203697155086535991547,1071090330370905151416390725671754530870754131427495468498106155574783948860042846609609517930840081386915867238808,71879966835138553809929046260078764791946191002699437435523425108031404430648766112840925035182147538218814296957636420019,588838156498144877067081980347198129574739094470900668117325208075647261737742184795300814432252698327655969167324533745623506,8774371986013106917512049138826858018079520861036256644353686242904120399408186162064853349919161030401414400284139993,588838176671972049621055334299803006081902810917214267264784512210171395698968061360097938180222173981486351311318999032242661,71879868330123062796850797680100695551981994715512461160812043535610233296460553983972783256167088718209775728395276100083,440672217840069263076333268612750243940040547678514023955968379674884683478722660672847520975345813262389416325392016864557558923451358640570110433030035225897888740573098123775]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 12232960305494295890782048670872456594580954394954258535437369398530372750199157454003632469386988659848065931442927472001888953840779399984773254164606649826190206893879161407837009270796290605737622246510179463033257250942683233488612069073331539720263234409835594853204218276356694807023692746098745849761294239943994470806726834145423907623901440731153701899687318124547335464768523414411453826059082980064632237004110763491862462178541254386955105604333011780074968347375579509458486742308555851867469901194050735921347266287095112086963138823955740135832516147340879783268187579124813625961672856789210727802843222577899643960209907500735838368913274129920087906129679065158387249365885032196576408887380034073024630010377366842973930311696526783827305226932898429504511110521628993482932831103085579840464781756115765460320967567697272436188254623307437335834184014993268322035441641202675646868930955353976664210011849114070719064043618893544920895734330426183160377061514187038023584583300876766644920697217729819720514392185372701524708909650133315404214663219948240559241585677801011369426232187193200847154218235888228817741858060756942588316693304310382813074264708322793456200503050713533708431821426711011017344073628547526454419587391432754453277018090784531039599559412028576788934742911926462435037056109931899908698813503236036263247842232639605581016004354827495643669561284671862411578800906323764430910568600833620415187221192860805604651739987767769793123782952501600038302694790723150447324612493444108435253595910041374982687396591524914744102397687236591714360185162529463308288751708685864716458465156947004055961112750882575520786704955656211367266511187913388323522079210805225197730157605827277116026068364236246443194609997603586647590806979683705884390605780113920986659286291230523865117975438422975326497940403709182541079102873332130807060377170959083150117123579655674102727815328502868980684003774125520344091763902449801660588335579426489836533414168025709357853119884477979099575754177255886404538440449257618552041590375867730850114904895639434840173845105255010881704963109427879700706839188789570805569776569308316403908901403631188859717995248890808170761656816268256186143235796980018815691170835055280492288843731133798863712993535031385135892544755007796633775522090701624912439294771710244970101477447904962204888996088383447099907111170236745208508402342825520641914422898938044140201287863257952938723573532031388259040694856013206189928808973770391883203968707452005916555712907705113633375689678134876786376531553848205582787896568066719418850156668996452135677980264524872415854639966320376608864878881051924129879686009144309306942805937233506669488525974657673148947003261404009579760617211093928098243713814942074187520636857225874937089427610797309926527903810220017487645891481835812268342581032588)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [130748331338362331874654558536270441139989350940666937365721924784820091250303727765431788052616999934800011919,547203734058749553899594487627686545,8497326629963096539883324382141146989077917017381132309431657299532072411879566531948027282647994893995769891551027867,69610103450203569577101915104423718780375209024278348537508373440552133086863341061650475506540343264458503607097537700516,294727873667982161684501074949503962444072067750,921533980321584991876333529539630985270721203238913887123337749162,1037271317134167058091226120866839232065175417160782752415228174886720356879116647600129033446481862197823861269163,1037271317167763229223893184025200866273702081332607434873747917910220193393573525667831447627195024596897968005805,5568285393234369664563456327041139067891605507228562281729372793932805416613199764922898739434153181966332806772211950399,4626777910722728809818839185253359175397883600389553516566164146019449207111241438707792067827997044103333144316108208366812242839,329669314529127011824483075406943396763,8497326630330056318441735823998878332326250927908811872181766731731959422274621406654962282614997054260218972132713377,362233777308130038105880238570134938531,38803199170247925010986973952662101699306410,184169367571315322725134444112179844047429137703853,70971833088759251016578083098681177932935003486230228078951653818384490439468169631551769535695421458010873305055252030385,3000202598806975374149335570832221643365771718020635874057427201022583920995772788002291523091072705675391109811918490351988702815160,8609089559560083567855416057241946095277056956,36348613544294089912403001204057021,36348613544294089948449396315562942,169926008843418702171281082927195287313401129340024539127909310851926166158746134947446991051576688849666873598660730230524715969,32453875896781345115909004045034434,8774372437392076608853660621849608268499487549591938264841375614324441723834625799549942562570930174547130637514548163,11419370060543033645108856791828147157077500873,297767599320549960002950986585326658507,69691372300930018442830211556301,2532120709826915751198744899543924651587531078875391606697448126876178780869918945596661128232759273467510112745869648846,8589247504806682855256204239,8747283257500203060253719285839582278407045362639096120822723936810115624288283529517413750511199575497748071963534288,2542211320508136936369205437979959921782999881546806813902161154423488868956533071857056155129537319778105027793711637457,69691375925493147428529279968211,38313243082525698025324901408893797280097236,38313243082525698008399644209923057177961429,309093609473020357625354575225215383572425086325139415252730622235279503221804089831909811674406352835129431109510102,2562386379444690082233847684994929257137894492675362617418376965710504840515275339410903290729978945304079045241732178903,2592645887387374839719173521853009802081793314429848438785227606975954146422498303526979310849405866944653095576086356952,21238955110708686995284392287907606504849496487381203199298630984489191009453260326026984578303378202812151466931411526722521,587020242497061264006237162738538663327545141472167792659838698899418127740851104414922015670516965878677607277441860530971610,38313243082525767351178093281168873294504923,312791306084509853875237264402589948257163674944388895867100899315798484385545644783801137394321752374050068709352412,21238955109477374301647064812523886501720008555975175666048131275711457700226766412216244687538261846295385319329010045527005,570911791224741243513593725497484255,11419293827322253826092536494857314374791701472,679722338041304891514000311715643457289934782382441042934313625908704519824854574662118658889879774171191722352157668,2562386379444304722945943669986016856122684827860630236746290672446286716571596758943965425892794242541953459680643752933,309094812348864558830757435447251460967336763333900482292921140178066573974735142173524132509248414526354127107236839,1785870989814090243561679597899646721172456,25077355765008415100774499250377098032279379499067261205749668166949716667706769848088613090438066691996045620398011180768970904390706168,37451906006933304778059645788263167765423102,69610099752507306766595294390199829451684456111105542674269079276823886032883183253737293940432423673114427216617292276735]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 524752988928886056785190219608372974400270334661353383548658934350260127398690207202333252203021576946449310322803299188013918525175769094174713155758026648558597430569147257587922945871221969700763418247295623191694931152410647495630839329482475661104726437982905537253391926239620787396815312815329057300291606334623062685538225243652740706163656200702453590027703065585013904054630291083071236480871231905137731062492805821119974780478520913176329692471878908845476891505110714418612378733600051493284500358236029838370321254972510345324330535481229916758445554457944518567846463228244716521925740374806776900451977375098280571989185455515053612324672879879301333449324527085684408482470777881871727531491220376543117982314827633201081251347114302945656314505952370420299609004328237351762754425524978678278807743197489642313138509513092517948759117065550726720967890066198620251368953254328022468214012108196931003266696416621138711436541917212561391777932663418501683452195540365041224580670923614791725043528492067047447045849381744967432686787874241453947730435138835616141975527188591227519842725957958904589509912724951179179051820306560338204624601643838655053997383916772601767547375272351727309118745332005971847201168165064300393166213828831828446468758658492342582718818324383536167832738315842164541546247750267742046918778226906652122250057296130712852633518824868426093948730481810073083192494372495004233619476355153822254303704346223440028254264044938712415956003357692066722747239192524499675707500043815260476102373767186270792838674746182235664506133329107573813919925545486617353462449016875858253962432554524009011518093258201691342977488223064349256952011767392092842240304902135872699164382851448716609601279955361234411963148091553468468247179508290302811362371704756314886076957702481584095044444963000431451984736236290419101834270042486926417758752141269882458801719151289063329340185523290565669012451567519890030220701122436963586279987014202646169566439767171184096580275937959359716080129845813276275648468784505750331083386845329432041536908244969165855625985747634238464499491225076658799169019325543041491319669058424542608245205404825538611844134426438968869511528995779843080420957184860065656730951695986244669620573208919589720748265892003212439633158711676088777852463249665342358205932370151501767159507524641318769381559837529179461332873898775224677158437080930774651187878633535659722588393377108106485758212103515676112139690513775403525162655669818957523789058842289119507046232697059033247189075834967721761620778852033101948398458036473423766330554428849520580091223370371188032927944051526417430113823788826807372193709620871446859947172598516313161323239100508611113082282199231453597228154495894374336571222408157747043903490936631147422054863232877430702772070443643251500278696795849862418006321201454649007856188003701822467714248839738547021252420389591568816418966719445114442308978990857162375624401197861682706344756363028925488781348449)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [570245937172537000763753543611386247757704471444374897652141191683070764888773288741741509539113891467657477357529521656538120,20743082420335966551636604405318511458709021159596339651198477739513281689236962206648268867373046977526703444163483876303966,2532120712232245411220809219629679977212517397830920894435413503894796342929095902180108475635838403262985413761244963938,2749631080396503214793483566998786656707686,309096014802666939033370114861317017107892063486963720349777917281955326447166352719027601240228853972464824171472349,27654925257603146255195526839449787765492998354249843330221659651041283925528795951657683887595,291121297022968532131775440974873077230,2532114553263447564561368448199230207874156596567811913154365529595906355841234640664333329712976066327271030272471180799]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1415513167341134387905704145828738503649891343371524266953788318306090384889191751836847491029632973580796719042350981842364582050223860167393751597079918809469362551861190279531345934750971390050127220860197811386184500514652517946517655519524205466525409587551827991181217609797056705582056480401006037680159417111462299484600109742100405734195609305889366047117080803492285670921222074921244063950060941697577060007388037191570560240052929375538600758110885214548380008526772816406190282460711684694475046956245437161215977294320789423895004148053182321193210606722355403584814345992447091317026239651379654658812715972251879021254336747592461629536109276525351791282250471693594859329571552229940303753907296697576258691681048765098148704264826456887077724564739738858362647189886672518673438082473403601906141567546919075013393857400857662581581557296353757959452208844111307884374881749420865661909470124334111526082597798580466514989156227912088377003542188779820339389502377801408574264265612822779262228996503833481613905603671780015793063161964598013491182433428133263097349978994926944301036277153742890217090805465372164760949112810278176281464608692434258738936076074254412101474849275914769785505935120993699793208082645588148178882439731949630313386629736522040849557972613339932981550508955545996317030282678276166028455236054547877865219956309815066995658856573467375191462342988373070336590593708250965802383940537816318798117802220580216552551896158440926445859336968094075241350071796413793576444133581156171796187099406332945620665470075824176159951546495816354571121682396033160970606132054760128353430943989207054712005851332803055743895420527210082877946827992152917378625180803829572670311763632968134179129246671286571830180916954659345621592039616175667145763091276169704314663853210087786347798950068663655551417882574846566590424053608046797398763302316003636565309463383977765358929421178651920052093357239784690161822594888319607935825871750692802349740348703687092377661793638228433166230265809773218073428881594837317219258262114119579275927819270725553759241883005010591058635155005872322677577431725535506183183152646197003904197632717557778909901693629422103584428216962748865563717565387773657141606139486628789065199663472444953504953070776692298835201563499884725549563521762620864813873670372973412525699041568403514277883942740134225241331145286628413731004818062888987493564966750053115078317960972214779134358715005014889959798171399174513917475370531027171371244881244098004679975670287463286392607891609829241271926883339347658258434414156508535798793081771100405928650036023664891221492231352292265025101833573370402090986311603902109226940271296045955515087794652600468640444964648999738380566307614980664624421665925517)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [19778919657102293315482612142195036967121886088293099116,4437086614293658086717048530548,3961654772113540659098331359219,4605889540950461313625724835117414848624051563247497682958259418626525355102093880293204584540141001438767102,1037271317134167058091226120866839232065175417160782752415228174886720356879116647600129033446481862197823861270527]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1730548561839843343016011729171914811079783208509315940962219258287076651336448422454101334603839389281481392584033717917274323214693673029959528337925280395286875359044392236474853244300552474155863698898467022125926557449762157999753412156081622602457470337705864255310943984979694264478633978505301200714632515341495012190276990957089187171414886070608862902528440211014975843082605592935487254364287710069547605603439389079018309101118510107162780541708501843518689348589187122114303296535484375177675014662857451167706942102859380300015670403804409783683279634065086185753362535647694368025669760070659159001679769461883898818336544854528771418819465024259780138708346674087742083565691137099655008861869922813767569232518790929790569661911789217938259214457376118936338851000994642876369372373982758901377718228803170189211060515305379282557224582835526142639042392768881474264456351619085234032495948738758264512023636000493484210268507983847915666372312146759972801733021448562850217329846882900596282339869333482245242339142027721008510044272179276751452854943492639245397392053153562371833264668278372498232837422104685728801107748752176630628103791893180138772255790694724210153314398146399675696625156906573754660739285774929391263155872125871052346973853311871790683870971480920760584158428392339012537874317162397520051300287331053702386183392750562759120114738206951435805459104146244014261090953340138061453536931708712673036301022700851502632025825385390496814103464359725513614493151358135209986049036468724746109286713704510182146346805624375525628329782293600011002932681989845348857215577434343528877585850162893703417138413425746591561927592393672233094583763413385406697195022867939457946305173458708393085185850935549672986548397700421257720331202289382334782903926148402258898463174946660561830065774565079847918419124124990128986262669092647754261284654416312608272431069186723700180321447178406650040501109199614519023626385936828999471787794006463480831110920486961152469189691274561342272962104909325846041627402915099274021370978365552665617192181153872417384250997953582263569950203012397036779138543936821347853893462869136526504560807630874677081111547220710934712925308085907211477733570454111506697048939805678205147401417608106301551613869432207619828909462630405746187348397204339830259920212067548739040799946133830836862039422207499624434220617344425792648051930137623360217269955483234724465602679987902479672698918550983242035130038552517127570366012665440187643687545346519341876434290817321577685379574461825007695407744817205453050653559609003036220674715451773374614305588389694194507937104622936394365378245468729157074312642889064484306685261567112083273778712536632285663822227477955541616468740624344758348708869677545532206207460947016872655710188475674018252)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6257226462421250224419200339273161993551803328612637969245602582897917536220772383391180989799377668615022607,2463368503615613578403886297608979230947353506719762,4626777910722705413223864033529707704732905530063971855405387708025833749444276869814967716276400662596536258200768897571411306523,1037271317149845271286470750340741328029154527107634270895870721631020280585863190698390160064148004650725111080989,169926008843412544404973736857354386780688396624723210211415528796137646943767837395458104261882352636221969412495077748682893343,8581055893497394586767828784211683511662045373858550946351156855215981581039052979204217598406627499996933056612116523,8581055893350610675344464207468590974362711809647462947257718260737597227257941836611860022112456150307960598231623788,70296009876373793168292362447251722210937901540361586927224265159943233134632304201517887652141326709528709341395556608112,271182389694265044307278292403639560305,70285922962938244962173203434297939398511023894353921828201997621551806858167017743693626606719206977571634814122220169330,368212220174723427184235459055332829541,45284876073451485238292872681126569934377898051385285307208603249307654358751632369501157113726848156465376747322793254824297,1037271317134167058091226120866839232065175417160782752415228174886720356879116647600129033446481862197823861270890,169926008843412544404973736857354386780696852030494208846895124914727643470203209119732163810896373121636850842837798764878604658,169926008843412544404973736857354386780695359150032947221092542345587107913280330892702444911850889857324357154594445178328689011,20742921001393132861935270612470017920052271316217275307183638847049742379537978831905928766556409137384761949654227183839604,169926008843412544404973736857354386780695359150032947221534281073374277511711000572383094885089998861681483259351702922682542453,2532094848802872663810457838436281484077764638272686277203651824809787914338445369901708339262562793446996256939369933175,1013490819000004036242023009968661048947037687203250965768296621244377852000591736101168688899425421182422103468408,417554255298692327967655877716400936311251799774771789109260560221854490358493476923769,169926008843412544404973736857354386780690385917668849357652866500483282534799597985142002245333319549482343336933001418999179642,1067908091873943697460278077867911630873756467153129458257499704714479203124669945198013617744468202036133401569659,8248601465829956880783882786765978246574100268918091103213127025675169051179965615191463422453169044094634465408690556,7989550346296547512709917053,414883085564644503206043160784463015427200444205087957538701413215567503454460457363838,536106215563154927814760926042761604,1013791469146576942736337049258184408919932827314551057404245134290155404946572423397688971491515521338421176019333,68632568400295185086391144642082335974213549413115034332251562148583850090673362528052219921555368326,50644907905840137325107950476106129467865824257978999052063213060342158145951476103,417554255298692327967655877716400936311252468797127745027954806293402669809338656336264,169926008843412544404973736857354386780696851119742176584773949460417406562790745108137325891718967085742002436553945425878559113,70981927391724830472157986084209970571150213750704382002160398165387617297091549624432216603310031636832307972996595820938,70981927391724573595827763811569734532887157125839584726662498556336525154646247604652908479584292173646548395090193262987,8248601465829956883517946192744743152039728052815117809904588961423229141250524032311143864031682366020003065705376140,68942213587457369642027596950114391410618401083205491521081698946094592685905095758968352400458570205312551348205191801230,2592645885282658610130356413910699118192032311865134523777280238031407359508609341870809700754564500090583584993374742927,70981927391724977287426382651957168364472798137783592281364080189022353294486224243640974951109801197332797805137290701201,169926008843412544404973736857354386780694364503560127651121460782981072039916756583275395797867180584822723518988105607771433362,570245937188548575606680865869979723546095148050057785526700159848678200361367216763355393634957528949163124848984557183150483,20742921001393132917024037760336955366658186936878043989779636333387768636854541183078256126746856384888750894580990977616276,35977523641029716586459776560930803765324181,366235668799679611102213814798855014168334596540183360073680243300919856115502931145545777284895316939122498122515641768135993750,20742921001393132861935270612470017917564501541103907496510696186631774334560134981917484853377482101563542785605472121629079,3061200654908253796481262115524548099476580510148457680975721114109830723948025410046045916050913749011199051395689976152032903539096,568345401262266238697397044963117551450030349364254996900595466768996573053181033110012854627116047826244176223492205128559002,20742921026022843936187890578793149403345708541094131978574707430172599010667273981574789628508954479893143834443720006150560,8304952660038204760337287820708063755968965583720241979319021426439756846534338849817779629340728175825609490956396961,3061298131577117097122540801801509759906182619148624415415103416573174091094091534851322206316854913211393883979632423579748447398308,1006909358621820908632561791106536029301724615822157935779368751744224851045907467690311275060333324182066066205093,69610099754611784423046007790531850056209657969144122823926842761712583223664971027959856855581861795156289919634825652648,570245937189778835731212728954226328593583217312955178233939677936445848885827360467632157659279262751280465253901386618350008,2532094848802872663810457838436281484077786871258887318258935044179057691894411977575831776556917901861127932490954156473,69610107143991160283897537123808043307704659318273317506993288615129463785199790257295615038313044683535928155599779506622,69610099754611784423046008458060393346408356134115269754455421212917930356242219805811407309071103775040663239242914310591,204621648563713196595010806372658126017259879115226,69610099755814385022782391334341519235921680765276101506508806474235472219975188877277911703772447667433122205579136313819,20742921001393132861935270612470017918560301473578239807457315821820753470459391278197597929008035352815897365091830766610909,69617927210908194027331571301172374026667779955926058582977471989772725756755380155687720115368879324143542010802402863588,2532094848803092857601019617170266446408492033536235634792847049690252918087368012679606363480963630103351177870867278315,1037271317161043994997359771393528539431996748498242498382043969305520226090682150054290964791052392117083146660334,4671998766621851734423377810665150133734713901731363837495213224576076545516367268863345366718739112855556168361447454025025956335,4671998766621851732769801961953545318991035549227046987264369385976590565425480257917805899831043906366367140524007166814103644659,11419293827320306704853768617203843376990300661,11565962696085689438197531713999856179668223186219735733555234611507020588513890140991644779187553797026660267439089397555900246039898617960039238406473099775]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 111028482558919627268922763433229339204584915130123452639577528209559306967823188695514161451235766247789845137214453959160412180546229805489373531897280596309646019895210376897748766428775937082187204295157682465497576382887726068176059874897284789337077819066210519714383815303521906529762968721163478474879067488871600587146975428804866261136310078647007179677852366591613060182650927884971331482948860543431196063607292815768925479360329618069349506616271095419113036398130809933393930378603950189779766870055721600417309059779793259729375230394905317135815026884190289703249384368652142738149563058897731457590706812467084281726260581464142475674546504849532995356383191372324671466200355964817054850615565807997013110011150253317238181743807223384141724684694885964221878662481745164988132122709269860513534466903691024047102500409192855478661397289288764269147922826944043740506980363517734716131829922918487076934111951698403959543751647559966671834793319148894723700657795409558654619782043244015607389520622510107980127134739734859373634432772026463247960259306136236151786443517980550316454017882739894397934251308389373733482604197150799256455107044669044860312134431672850002672684132235265132606843524550032423014821168659378228314096404026545599782240668135828633999024843701181655582794074459532517303283563378818139646630660561444567760008416648704731874251255322088042128358000555361065773967965035357185497219953274645410180624057254240244916086496327290175259349133786035353448566168518865770502539482559956482761444829052201183087850743723105572455387458989413542013678585138997438346576937000354492896455368770653900856320613238478389729549858119317476083078593401676160828513363080994350971476265050544026794901707607844682566765169044890650895876654424401004273055177868449248935088957229488784667365843328893367525789417394224423407762934410909445801775902546623334665259618190591513794265878560550538674972513465149707457105467630550680526406074644497062537524361022722314868127107601934785491546098372213722645489797166513549850100630752282001652731320123522476061910606370543481282692012928416995519726081145862105823249500172366218910734296247192216709895020730440425670682840974877212463880533407450760753157028468172645304254859281231638869843167865002840468701336429503077033603239154566766000847223358021483283475952044154529003503253394915197249279068329443758509567817028146291210682863538302017720070798996601541990784032611848654421299642054526104415032128295320269535576733950007110571412080842810481771097936529018567953979765359716216986614712585648042487585240912905478132683532791805908075009439839736367957859031812890880471951052898778380515527411199513587938330165919484564713136042046373752625639546506980098741481949659659380900921656173073190863453722442430515698324010776068340278932236443532857250440555534277419288373088732989174470922141723758467474538476292923769839692884822239413243319821231127158232740247679816453761335944426339550614903741149897260294578492398206410313433141061794156882215877363611452736696421537667676984844559822152126136783179278035227750012775455362534830)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [8497326629944697033818863973974776204730856685349633612665158963078539699174317103698912454310087827503967646460783269,8664553383749368037824089503642012446392532255027791749859893605929059418577725155025457526001023284032492230949317286,8415784179764115712876255834843031358177796106589434269904559779633352977091056681188274815750953536971021098256804710,8136552010708960085719051893214174632778364604277668512915232528266807210331132466203396639764780680292226331228351415,8136552010708960083258027672459959750281532544264731695942611296294049216213489644437563757228716641964370676609559510,1027351073262284352680956456894522841020948051115078293240589602048720807450891035324094914732465035917298323532761,10873545542902129483179292696596503172819685303529376393160810408924,564856347969240374915906218711948735860279130048269039279570576580603755455062196055025741143898186281538457984269906453048292,1425938563119472226479739743436284597268340533344816950014230574636022441066110320610260938861394996990276041594132435574512634542349597830948478198590463]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 785360008377118633736548316514196486824574911960500198732842702177489632295497147796164928614345733842318219914533783730240471814300941556371468097633070470542421683347877140448713706736395160279019758734449825053431476932198362659415293931197343493007720930534078975986368379479478835207216619050461517038369283338286608089375056713663110570601700490369751614612604860805442964645055592951736502230116213988085947614881806065489715988729335735540757947637213160805707694261671392045508733628802753491741878729411775798742999221272998997506042004057437667993542495291233248586739545144838460020696267887330676394519497475285861911580987272840023358705245486792785943639521162459122547836801584456457120289626008237092636685474031228425892264012646210424866093549710917563063034864938747144222342823241324924156980181061277325298253159569511209374745276217287192037910897200617958230984377185796827419221046063414684448969741053478518765482206339042704532852658953722706015113905918048231525228022004058677199364529225143491013118435570698741293454981202055401202985743522346266589501469197321556211876500341806713440762043877881840385604808378520644333038463277048965063703090130781889274761849487998811059562982329261763741056432683152655061904530967838858791334017470153714577176040694426928651954165626789880430397717808187595575727659709137523686724555467133203457480101594106258792019723061145718974172080102122445701227752014601009467010699290919408892615075938441543824320942517763646093319198906109949695323370741028920566171719853003454995761580642206994846782582249414401312457143414320102939867594406823689221646498111340787775395094634973154749107020765959947926663939007113297607744049071202271914845797961962861508858054638916387092479689777841469207148909378548814808230796893439117180476273104146144869104829341270916836087119101697910706070045960140500730970217916123047195089701572837902894967157879072760385492785289565916622754360953933912471306736296858709004225233699984320788599411924603192773163882090343848845287488806524820955094085733069976086789895821612533458261965541587587276529320650458599263639088165298873235411796636019659818323650443418779289960786732567638867269012149294012009993159739991839399516317844050238530061774877809127297820315458293715010385266056054228460295013180162283597557728417102469544858030839719593873670702751987942559546582020309015544773625803716698476417603024232877861673709852554587137509887686430712266533554443238728462086149924741163639240739069911852353811385908832618170170213163350809050296584886356000987195474220670291064936119033068568031824912277685784543238901059910514019869900731827401225535334965548726357134071608210997869420434961825343247536119954088906258388870105554337613339524237505521261615354246725164472804515351216128252456607008440820)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [562238000335140744880936889068819058774038161567063689460229050391930251385826976170376914954795694009677]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 334 s14 11264 (Replay.Compact.unpack 334 11264 5970482880495352958634749032982054783818125327323334749903778460618213775361623146071373611266852302787627004749284088906797104168265355462726007939177748157637005673864967353384628443329318174093071809766531522093851677022082489853674211065818263826842393887834952137756983973539723487218667501889209979369995642884206051567612090095319232989245455425766567852108148452184403385050454262623558220418303165154565512000954460320382613550194212521184828305847857017736537175347566003701845333856173200643432463889504776059161849046233946285408054721480339550158276359316978629488647793944079309680640316181410760766349179294742645927600663960185861009469152700650255506870370305871467438863581829111240346410784833974713603391095967373004254995656351485134866460816155387786332312403222765374069143501406471190502862952195485916644314290643071067471909364795142217031009404138749981334354472736194982571371086767117201207291531391316533306008452574239146011322086746849186907257300867634681792284938007197994584533655865084921794431646959379784493422295308582321117090024960485310196267477257536293932325842122099836246058859576227405442985832563437313021015345538541834445399121336834212622178783103371685675209723510154685842065006083181237344831966725377171407029040826380765789353805066064722677057065858361411374331444351400382245769667250096175859755813054824319567848585158321414975745450637252287341754855305179396861177468718883304411094145551945928682688201785523226580494972167519991843874044780657792011608278507740332962711440390883860044365917649102447926619615659139258985450776004437942717938481013739473107066002144679870704411363427560625464223835403602655672007985438539691614798391191926722508204768173935263934050143065913183915395415313108542446182574202633076083669078302845423514169529975650846413686757764006476269604511548676)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 3618503004345730155203496746462261234435906618451013653197933472835876946536 := by
  have h := step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))) 11597
  rw [show get s15 11597 = 3618503004345730155203496746462261234435906618451013653197933472835876946536 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 3618503004345730155203496746462261234435906618451013653197933472835876946536)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = false)
    (b16 : f 16 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = true)
    (b24 : f 24 = true)
    (b26 : f 26 = true)
    (b29 : f 29 = false)
    (b48 : f 48 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b65 : f 65 = true)
    (b67 : f 67 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 3618503004345730155203496746462261234435906618451013653197933472835876946536 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (3618503004345730155203496746462261234435906618451013653197933472835876946536 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=30 ∨ z.val=33 ∨ z.val=45 ∨ z.val=47 ∨ z.val=49 ∨ z.val=53 ∨ z.val=58 ∨ z.val=96 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=131 ∨ z.val=135 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=181 ∨ z.val=204 ∨ z.val=227 ∨ z.val=251 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b16,b22,b23,b24,b26,b29,b48,b49,b51,b61,b65,b67,b76,b77,b86,b90,b102,b113,b125] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have b15 : plus l z d 15 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j10.mp (eq.mp a))
  have b16 : plus l z d 16 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 16 = true ↔ (∃ i,(z i).2.val=15 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 15 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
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
  have b24 : plus l z d 24 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 24 = true ↔ (∃ i,(z i).2.val=23 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 23 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b16 b22 b23 b24 b26 b29 b48 b49 b51 b61 b65 b67 b76 b77 b86 b90 b102 b113 b125
