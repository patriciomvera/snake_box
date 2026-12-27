import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private theorem bLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 117111747322053)) (leaf 38521659407)) (.fork (.fork (leaf 4473317) (leaf 931005867666333557036501631032)) (leaf 53331750395977))) (.fork (.fork (.fork (leaf 4292989) (leaf 138004616012003)) (leaf 455456154355)) (.fork (.fork (leaf 55794309) (leaf 1267728283084220674327277469824)) (leaf 69826975162455)))) (.fork (.fork (.fork (.fork (leaf 681) (leaf 132503030849709)) (leaf 50467438656)) (.fork (.fork (leaf 5014110) (leaf 1129071441495734758279226654792)) (leaf 62129856913511))) (.fork (.fork (.fork (leaf 4424137) (leaf 141304358985919)) (leaf 473711993635)) (.fork (leaf 57449295) (leaf 99517815234611))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩,(carry (bothC h 6 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 16 32 5 (by decide +kernel))⟩,⟨⟨(monoC true 17 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 31 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [51, 52, 55, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩,(incC true 28 56 9 (by decide +kernel))⟩,⟨(monoC true 26 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 124801751244899)) (leaf 43219853397)) (.fork (.fork (leaf 4506085) (leaf 1049843277800703140339202981928)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4407731) (leaf 141303956185305)) (leaf 464718308107)) (.fork (leaf 56515293) (leaf 92919001325703)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 134702591025205)) (leaf 437334549187)) (.fork (.fork (leaf 54483429) (leaf 1163737994057491022557568221270)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4456849) (leaf 836910939368709853920291733522)) (leaf 26941189365801)) (.fork (leaf 58383297) (leaf 106115288703129))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩,(incC true 22 44 8 (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 4 8 2 (by decide +kernel))⟩,⟨⟨(monoC true 10 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 119311441764505)) (leaf 41743278143)) (.fork (.fork (leaf 4489723) (leaf 990414902064898750246514917392)) (leaf 53332690001951))) (.fork (.fork (.fork (leaf 4342101) (leaf 139105067163771)) (leaf 461496689413)) (.fork (leaf 56154801) (leaf 83022725570691)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 132507057627309)) (leaf 52883652708)) (.fork (.fork (leaf 53565813) (leaf 1143928535577249675704961974350)) (leaf 66527500754985))) (.fork (.fork (.fork (leaf 4440493) (leaf 742796666782183246296282071052)) (leaf 476933612333)) (.fork (leaf 57842559) (leaf 103915996946589))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 20 41 6 (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 49 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩,(incC true 30 61 11 (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 128108474212521)) (leaf 46843117578)) (.fork (.fork (leaf 4530727) (leaf 1084509830141125496230477217846)) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4407779) (leaf 141304224751857)) (leaf 470490374939)) (.fork (leaf 57072417) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 136904835670185)) (leaf 450892194535)) (.fork (.fork (leaf 54876693) (leaf 1238016210762704572061983604852)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 4465183) (leaf 871577492225609516479488393296)) (leaf 40134925950981)) (.fork (leaf 58384727) (leaf 112707257376845))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 4 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 26 52 7 (by decide +kernel))⟩,⟨(monoC true 24 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,(incC true 13 26 4 (by decide +kernel))⟩,⟨⟨(monoC true 12 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 42 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 54, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 119309428007063)) (leaf 40132468775)) (.fork (.fork (leaf 4489629) (leaf 945862961526514563876414799934)) (leaf 53332287348821))) (.fork (.fork (.fork (leaf 4309361) (leaf 138005152948451)) (leaf 457066963705)) (.fork (leaf 55974555) (leaf 72020360470531)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 132505178595533)) (leaf 51809779796)) (.fork (.fork (leaf 5218380) (leaf 1138976170883397857448144502860)) (leaf 66526426865737))) (.fork (.fork (.fork (leaf 4424185) (leaf 673482905652448238364382052364)) (leaf 475322802985)) (.fork (leaf 57645927) (leaf 101716973625397))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel))⟩,(carry (bothC h 18 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 17 35 6 (by decide +kernel))⟩,⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 41 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,(incC true 29 59 10 (by decide +kernel))⟩,⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 125908377247941)) (leaf 44562194537)) (.fork (.fork (leaf 4522421) (leaf 1064700371882249584611597336622)) (leaf 61029942616163))) (.fork (.fork (.fork (leaf 4407759) (leaf 141303956283625)) (leaf 466329117457)) (.fork (leaf 56892171) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 136901614280857)) (leaf 444985893593)) (.fork (.fork (leaf 54680061) (leaf 1193447346517305449837751713954)) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4456905) (leaf 846815668756404478836625522710)) (leaf 34636831121435)) (.fork (leaf 58384693) (leaf 109411541508227))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 51 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116] (by decide)) (by decide +kernel))⟩,(incC true 23 47 9 (by decide +kernel))⟩,⟨(monoC true 23 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩,(incC true 9 19 4 (by decide +kernel))⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩,⟨(endC h 25 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 121509793849421)) (leaf 42686259806)) (.fork (.fork (leaf 4506025) (leaf 1010224360840220446634527490072)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4366867) (leaf 140204578857083)) (leaf 463107498759)) (.fork (leaf 56335047) (leaf 87421576536091)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 133606435217507)) (leaf 54225993848)) (.fork (.fork (leaf 53926305) (leaf 1158778375661147563935220793428)) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 4440533) (leaf 767577834835439091427274276902)) (leaf 11545476112387)) (.fork (leaf 58039191) (leaf 106113677893785))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel))⟩,(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 21 42 7 (by decide +kernel))⟩,⟨(monoC true 20 6 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 130307497500845)) (leaf 48856629288)) (.fork (.fork (leaf 4555257) (leaf 1119166712108022117865006071876)) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4424089) (leaf 141304358510783)) (leaf 472101184289)) (.fork (leaf 57252663) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 136905641205941)) (leaf 452637237995)) (.fork (.fork (leaf 55401045) (leaf 1267728283010415679234809266304)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4473269) (leaf 911196409186092210184164016176)) (leaf 52229017165851)) (.fork (leaf 58384765) (leaf 114912724033613))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel))⟩,(incC true 27 55 8 (by decide +kernel))⟩,⟨(monoC true 25 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩,(incC true 14 28 6 (by decide +kernel))⟩,⟨⟨(monoC true 15 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(endC h 61 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 118210990497927)) (leaf 39058595863)) (.fork (.fork (leaf 4473337) (leaf 935920755438411884356153589818)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 4301323) (leaf 138005018599603)) (leaf 455724622579)) (.fork (leaf 55827081) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 132505178579089)) (leaf 51004375112)) (.fork (.fork (leaf 5021748) (leaf 1134023806189564056888371396682)) (leaf 65427854876711))) (.fork (.fork (.fork (leaf 4424153) (leaf 141304358985967)) (leaf 473980461859)) (.fork (leaf 57613155) (leaf 100615582834823))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 21 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩,(incC true 16 32 7 (by decide +kernel))⟩,⟨(monoC true 17 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,(carry (missingC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,(incC true 28 56 11 (by decide +kernel))⟩,⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 125906229502117)) (leaf 43756789853)) (.fork (.fork (leaf 4522397) (leaf 1054795642494563965795006758954)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 4407743) (leaf 141303956250857)) (leaf 466060649233)) (.fork (leaf 56548065) (leaf 95115071037483)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 134705544192197)) (leaf 443375084243)) (.fork (.fork (leaf 54516201) (leaf 1168690358751333830316596461656)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4456873) (leaf 841863304062557166928214392852)) (leaf 34636696870927)) (.fork (leaf 58384681) (leaf 107211444477955))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 45 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel))⟩,(incC true 23 47 7 (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)) (by decide +kernel))⟩,(incC true 8 16 3 (by decide +kernel))⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel))⟩,⟨(endC h 19 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 121506840682651)) (leaf 42548682827)) (.fork (.fork (leaf 4497955) (leaf 1010214688548219814063071363096)) (leaf 56628540153895))) (.fork (.fork (.fork (leaf 4358453) (leaf 140204577906811)) (leaf 461765157637)) (.fork (leaf 56187573) (leaf 85214231765019)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 132507191861423)) (leaf 53689057392)) (.fork (.fork (leaf 53746059) (leaf 1153833264669796396540917596242)) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4440517) (leaf 762606125262424593148619816980)) (leaf 478410187567)) (.fork (leaf 58006419) (leaf 105015105871919))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 60 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel))⟩,(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩,(incC true 20 41 8 (by decide +kernel))⟩,⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩,(carry (missingC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 2 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)) (by decide +kernel))⟩,(incC true 31 62 11 (by decide +kernel))⟩,⟨(monoC true 29 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 130303738617901)) (leaf 47380054034)) (.fork (.fork (leaf 4538777) (leaf 1104319288879598739917588643902)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4407803) (leaf 141304224768237)) (leaf 470758843163)) (.fork (leaf 57105189) (leaf 97318390243373)))) (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 136904835899593)) (leaf 452368769771)) (.fork (.fork (leaf 55040553) (leaf 1247918824308831417896466317432)) (leaf 69823216672799))) (.fork (.fork (.fork (leaf 4473257) (leaf 911196409186092210183895384112)) (leaf 48934106603593)) (.fork (leaf 58384753) (leaf 113809185431687))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,(carry (missingC h 8 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel))⟩,(incC true 26 52 9 (by decide +kernel))⟩,⟨(monoC true 24 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 14 28 4 (by decide +kernel))⟩,⟨⟨(monoC true 13 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 55 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 119311307448473)) (leaf 40669405231)) (.fork (.fork (leaf 4489677) (leaf 990405230067978467210733617168)) (leaf 53332689936415))) (.fork (.fork (.fork (leaf 4325753) (leaf 139103053652125)) (leaf 457335431929)) (.fork (leaf 56007327) (leaf 76425118900227)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 132506789388457)) (leaf 52212482138)) (.fork (.fork (leaf 53002939) (leaf 1138976170883411369896696709196)) (leaf 66526963769429))) (.fork (.fork (.fork (leaf 4432411) (leaf 732911281978543932467369525284)) (leaf 476665144109)) (.fork (leaf 57809787) (leaf 101717107974297))))) :=
  ⟨⟨⟨⟨⟨(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩,(incC true 17 35 8 (by decide +kernel))⟩,⟨(monoC true 18 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 44 (by decide)) (by decide +kernel))⟩,⟨⟨(incC true 2 4 1 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel))⟩,(incC true 30 61 9 (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 128106595147973)) (leaf 45501833335)) (.fork (.fork (leaf 4522489) (leaf 1074605100974805312646807699506)) (leaf 62125695672361))) (.fork (.fork (.fork (leaf 4407767) (leaf 141304224686273)) (leaf 467671458581)) (.fork (leaf 56924943) (leaf 96214716899371)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 136903762026649)) (leaf 447939044063)) (.fork (.fork (leaf 54843921) (leaf 1208304440598833875863278780520)) (leaf 68727732019293))) (.fork (.fork (.fork (leaf 4456953) (leaf 871577492225609516479219892256)) (leaf 37933755179011)) (.fork (leaf 58384713) (leaf 110511187370119))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel))⟩,(carry (bothC h 58 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 24 49 8 (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [21, 55, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 11 22 4 (by decide +kernel))⟩,⟨⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩,⟨(endC h 35 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 121510330736797)) (leaf 42951385169)) (.fork (.fork (leaf 4506057) (leaf 1020129090227928585098253926428)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4407723) (leaf 141303419347177)) (leaf 464449839883)) (.fork (leaf 56367819) (leaf 89619258433539)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 134702322458677)) (leaf 54628696190)) (.fork (.fork (leaf 54303183) (leaf 1163737993836125587323841855574)) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4440549) (leaf 827006209981051255601953816590)) (leaf 22541129293829)) (.fork (leaf 58203051) (leaf 106114751766697))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel))⟩,(carry (bothC h 39 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)) (by decide +kernel))⟩,(incC true 22 44 6 (by decide +kernel))⟩,⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [82, 122, 26] (by decide)) (by decide +kernel))⟩,(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 9 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 132503030833297)) (leaf 49796268086)) (.fork (.fork (leaf 4972590) (leaf 1129071441200555326253214793800)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4424105) (leaf 141304358969537)) (leaf 472369652513)) (.fork (leaf 57285435) (leaf 99516339658901)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 138004481728683)) (leaf 454113813233)) (.fork (.fork (leaf 55433817) (leaf 1267728283084220669928156954752)) (leaf 69826572574823))) (.fork (.fork (.fork (leaf 4473301) (leaf 931005867666333555936184696888)) (leaf 53328528793617)) (.fork (leaf 58399683) (leaf 114912724066501))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel))⟩,(incC true 27 55 10 (by decide +kernel))⟩,⟨(monoC true 25 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel))⟩,(incC true 15 31 6 (by decide +kernel))⟩,⟨⟨(monoC true 15 6 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel))⟩,⟨(monoC true 31 11 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 118207768879239)) (leaf 38655893521)) (.fork (.fork (leaf 4473321) (leaf 931005867666333557036501762104)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4292991) (leaf 138004750229731)) (leaf 455590388467)) (.fork (.fork (leaf 55810695) (leaf 2832537685053138941085243776625896084418019386)) (leaf 69827109511271)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 132504104607917)) (leaf 50601672770)) (.fork (.fork (leaf 5014111) (leaf 1129071441495734758279360872520)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4424149) (leaf 141304358985951)) (leaf 473846227747)) (.fork (leaf 57465681) (leaf 99517816152117))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,(carry (bothC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩,(incC true 16 32 6 (by decide +kernel))⟩,⟨⟨(monoC true 17 7 (by decide)),(carry (leavePort h 60 (sub (by decide)) [62, 63, 57, 53, 45, 29, 126, 127, 121, 117, 109, 93] (by decide +kernel)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel))⟩,(incC true 28 56 10 (by decide +kernel))⟩,⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 82, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 124802288115811)) (leaf 43488321625)) (.fork (.fork (leaf 4522393) (leaf 1049843277800734667185862017064)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4407735) (leaf 141303956250817)) (leaf 464852542219)) (.fork (leaf 56531679) (leaf 95111044505643)))) (.fork (.fork (.fork (.fork (leaf 4243795) (leaf 134705544077493)) (leaf 437468783299)) (.fork (.fork (leaf 54499815) (leaf 1163737994057491022557568614486)) (leaf 68725987057749))) (.fork (.fork (.fork (leaf 4456857) (leaf 841863303177095435342177665044)) (leaf 29140078338053)) (.fork (leaf 58384657) (leaf 106115691372719))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 43 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 22 44 9 (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩,(incC true 4 8 3 (by decide +kernel))⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩,⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 120407060602907)) (leaf 42414448713)) (.fork (.fork (leaf 4489729) (leaf 990414902064898750246649167888)) (leaf 56628003282983))) (.fork (.fork (.fork (leaf 4342103) (leaf 139105067229307)) (leaf 461630923525)) (.fork (leaf 56171187) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 132507057823917)) (leaf 53286355050)) (.fork (.fork (leaf 53582199) (leaf 1143928535577249675705230409806)) (leaf 66527500755017))) (.fork (.fork (.fork (leaf 4440501) (leaf 757673105447744466510940487698)) (leaf 478275953455)) (.fork (leaf 57990033) (leaf 105015105675311))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩,(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel))⟩,(incC true 20 41 7 (by decide +kernel))⟩,⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩,(carry (missingC h 52 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)) (by decide +kernel))⟩,(incC true 31 62 10 (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 129207986053219)) (leaf 47245819920)) (.fork (.fork (leaf 4538769) (leaf 1084509830362490931463398277174)) (leaf 62128917192777))) (.fork (.fork (.fork (leaf 4407799) (leaf 141304224768221)) (leaf 470624609051)) (.fork (leaf 57088803) (leaf 97318389293101)))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 136904835899561)) (leaf 451026428647)) (.fork (.fork (leaf 55024167) (leaf 1242968575345848894931856703606)) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4473241) (leaf 911196409186092209084383756336)) (leaf 48933703852041)) (.fork (leaf 58384737) (leaf 112711552966797))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel))⟩,(incC true 26 52 8 (by decide +kernel))⟩,⟨(monoC true 24 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩,(incC true 13 26 5 (by decide +kernel))⟩,⟨⟨(monoC true 13 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,⟨(endC h 47 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 119309428072601)) (leaf 40266702889)) (.fork (.fork (leaf 4489665) (leaf 965653078595662189055595044870)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4325729) (leaf 138005287166179)) (leaf 457201197817)) (.fork (leaf 55990941) (leaf 72022507954179)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 132506789159081)) (leaf 51944013910)) (.fork (.fork (leaf 5218911) (leaf 1138976170883411369896294056012)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4424193) (leaf 713101823203226734181090525200)) (leaf 475457037097)) (.fork (leaf 57662313) (leaf 101716973658265))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 0 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide)) (by decide +kernel))⟩,(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩,(incC true 17 35 7 (by decide +kernel))⟩,⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩,(carry (missingC h 42 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)) (by decide +kernel))⟩,(incC true 29 59 11 (by decide +kernel))⟩,⟨(monoC true 27 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 127008827564131)) (leaf 45099130993)) (.fork (.fork (leaf 4522433) (leaf 1064700371882249584611865968782)) (leaf 62125695672337))) (.fork (.fork (.fork (leaf 4407763) (leaf 141303956300009)) (leaf 467537224469)) (.fork (leaf 56908557) (leaf 95119231787051)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 136903761928345)) (leaf 445120127705)) (.fork (.fork (leaf 54696447) (leaf 1198399711211152762293703704676)) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4456945) (leaf 871577492225609515379708264480)) (leaf 34638307647519)) (.fork (leaf 58384695) (leaf 109412615250051))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel))⟩,(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,(incC true 24 49 7 (by decide +kernel))⟩,⟨(monoC true 23 8 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 9 19 5 (by decide +kernel))⟩,⟨⟨(monoC true 11 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel))⟩,⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 121510062301261)) (leaf 42817151055)) (.fork (.fork (leaf 4506029) (leaf 1010224360840251973481186525208)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4407687) (leaf 140204713140347)) (leaf 463241732871)) (.fork (leaf 56351433) (leaf 88521223381137)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 134702322065461)) (leaf 54494462076)) (.fork (.fork (leaf 53942691) (leaf 1158785629363652716748094996564)) (leaf 66528440279127))) (.fork (.fork (.fork (leaf 4440547) (leaf 812149115899509319876720771140)) (leaf 18144022454295)) (.fork (leaf 58186665) (leaf 106114751766673))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩,(incC true 21 42 8 (by decide +kernel))⟩,⟨(monoC true 20 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel))⟩,(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 7 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 131404458745903)) (leaf 49259331630)) (.fork (.fork (leaf 4563499) (leaf 1129066605497276867736515969096)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4424093) (leaf 141304358904001)) (leaf 472235418401)) (.fork (leaf 57269049) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 137997233135739)) (leaf 453979579121)) (.fork (.fork (leaf 55417431) (leaf 1267728283084202655529647472768)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4473289) (leaf 911196409186092210184164016208)) (leaf 52232641437727)) (.fork (leaf 58384767) (leaf 114912724066449))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩,(carry (missingC h 22 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩,(incC true 27 55 9 (by decide +kernel))⟩,⟨(monoC true 25 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩,(incC true 15 31 5 (by decide +kernel))⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel))⟩,⟨(endC h 62 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 118211393151111)) (leaf 39729766433)) (.fork (.fork (leaf 4489617) (leaf 940910596906454227163330347068)) (leaf 53332287348809))) (.fork (.fork (.fork (leaf 4309289) (leaf 138005018599635)) (leaf 455858856691)) (.fork (leaf 55958169) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 132505178579145)) (leaf 51407077454)) (.fork (.fork (leaf 5021876) (leaf 1138976170440675999679115264076)) (leaf 65427989127267))) (.fork (.fork (.fork (leaf 4424165) (leaf 141304358985975)) (leaf 475188568873)) (.fork (leaf 57629541) (leaf 100616656707719))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 48 0 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [103, 107, 67] (by decide)) (by decide +kernel))⟩,(carry (bothC h 15 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩,(incC true 16 32 8 (by decide +kernel))⟩,⟨(monoC true 18 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 38 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 25 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel))⟩,(incC true 29 59 9 (by decide +kernel))⟩,⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 125907840344261)) (leaf 43891023967)) (.fork (.fork (leaf 4522419) (leaf 1059748007188411278803332268172)) (leaf 61029808365639))) (.fork (.fork (.fork (leaf 4407755) (leaf 141303956283609)) (leaf 466194883345)) (.fork (leaf 56875785) (leaf 95115071070253)))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 134705812644067)) (leaf 443509318355)) (.fork (.fork (leaf 54663675) (leaf 1183547452611514839355532492894)) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4456897) (leaf 846815668756404478836625424406)) (leaf 34636696870935)) (.fork (leaf 58384685) (leaf 109411004637315))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩,(carry (bothC h 46 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 108] (by decide)) (by decide +kernel))⟩,(incC true 23 47 8 (by decide +kernel))⟩,⟨(monoC true 23 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel))⟩,(incC true 8 16 4 (by decide +kernel))⟩,⟨⟨(monoC true 11 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 121509793800269)) (leaf 42682916941)) (.fork (.fork (leaf 4506001) (leaf 1010224359954776731096469012504)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4358455) (leaf 140204578791547)) (leaf 462973264647)) (.fork (leaf 56318661) (leaf 85218258313243)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 133606032564323)) (leaf 53823291506)) (.fork (.fork (leaf 53762445) (leaf 1153833264669805403740172337234)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4440525) (leaf 767577834835439091427274178582)) (leaf 7147429601283)) (.fork (leaf 58022805) (leaf 105015105904687))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel))⟩,(carry (bothC h 37 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩,(incC true 21 42 6 (by decide +kernel))⟩,⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel))⟩,(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 130306960629957)) (leaf 48453926946)) (.fork (.fork (leaf 4555249) (leaf 1109252612881106658073752371264)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 4424081) (leaf 141304224768245)) (leaf 470893077275)) (.fork (leaf 57236277) (leaf 97318390276241)))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 136905372803273)) (leaf 452503003883)) (.fork (.fork (leaf 55056939) (leaf 1252872095844639916863203786938)) (leaf 69825364418591))) (.fork (.fork (.fork (leaf 4473267) (leaf 911196409186092210184163819568)) (leaf 52228882915343)) (.fork (leaf 58384761) (leaf 113812943986823))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 118] (by decide)) (by decide +kernel))⟩,(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,(incC true 26 52 10 (by decide +kernel))⟩,⟨(monoC true 25 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩,(incC true 14 28 5 (by decide +kernel))⟩,⟨⟨(monoC true 13 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel))⟩,⟨(endC h 59 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 119311441666201)) (leaf 41206341687)) (.fork (.fork (leaf 4489713) (leaf 990414901474535384244131266576)) (leaf 53332689952847))) (.fork (.fork (.fork (leaf 4334095) (leaf 139105066262651)) (leaf 460154348287)) (.fork (leaf 56138415) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 132506789388489)) (leaf 52615184480)) (.fork (.fork (leaf 53188935) (leaf 1138976170883411369896697168012)) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4440477) (leaf 737863646672391243276268879882)) (leaf 476799378221)) (.fork (leaf 57826173) (leaf 102814874558491))))) :=
  ⟨⟨⟨⟨⟨(carry (portPin h 12 1 (sub (by decide)) (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel))⟩,(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel))⟩,(carry (cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel))⟩,(incC true 19 38 7 (by decide +kernel))⟩,⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩,(carry (missingC h 47 (by decide)) (by decide +kernel))⟩,⟨⟨(monoC true 3 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩,(incC true 30 61 10 (by decide +kernel))⟩,⟨(monoC true 28 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 128107132035271)) (leaf 45636067449)) (.fork (.fork (leaf 4522497) (leaf 1079557465668652625655670014100)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4407775) (leaf 141304224751809)) (leaf 467805692693)) (.fork (leaf 57056031) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 136903762043033)) (leaf 448073278175)) (.fork (.fork (leaf 54860307) (leaf 1228109365533442170262822191216)) (leaf 68727732084829))) (.fork (.fork (.fork (leaf 4456961) (leaf 871577492225609516479488393248)) (leaf 40133315338245)) (.fork (leaf 58384725) (leaf 112706183635021))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel))⟩,(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel))⟩,(incC true 24 49 9 (by decide +kernel))⟩,⟨(monoC true 24 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel))⟩,(incC true 11 22 5 (by decide +kernel))⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 124801482793059)) (leaf 43085619283)) (.fork (.fork (leaf 4506083) (leaf 1049828770395719859609753681960)) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 4407727) (leaf 141303956054201)) (leaf 464584073995)) (.fork (leaf 56498907) (leaf 91819355463811)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 134702322573365)) (leaf 435857973953)) (.fork (.fork (leaf 54319569) (leaf 1163737994057491022556762914902)) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4440565) (leaf 836910939368709852820780105746)) (leaf 25840603766799)) (.fork (leaf 58219437) (leaf 106114751783085))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel))⟩,(carry (bothC h 40 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 108, 92] (by decide)) (by decide +kernel))⟩,(incC true 22 44 7 (by decide +kernel))⟩,⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel))⟩,(incC true 3 7 2 (by decide +kernel))⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩,⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 132503030833321)) (leaf 50064736314)) (.fork (.fork (leaf 4972718) (leaf 1129071441495703231432567619656)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4424117) (leaf 141304358969585)) (leaf 473577759523)) (.fork (leaf 57432909) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 138004481728715)) (leaf 454248047345)) (.fork (.fork (leaf 55777923) (leaf 1267728283084220674326203465856)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4473315) (leaf 931005867666333557035696324664)) (leaf 53331750395921)) (.fork (leaf 38118957065) (leaf 114912858317001))))) :=
  ⟨⟨⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel))⟩,(incC true 28 56 8 (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,(incC true 15 31 7 (by decide +kernel))⟩,⟨⟨(monoC true 17 5 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel))⟩,(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 117111747322053)) (leaf 38521659407)) (.fork (.fork (leaf 4473317) (leaf 931005867666333557036501631032)) (leaf 53331750395977))) (.fork (.fork (.fork (leaf 4292989) (leaf 138004616012003)) (leaf 455456154355)) (.fork (.fork (leaf 55794309) (leaf 1267728283084220674327277469824)) (leaf 69826975162455)))) (.fork (.fork (.fork (.fork (leaf 681) (leaf 132503030849709)) (leaf 50467438656)) (.fork (.fork (leaf 5014110) (leaf 1129071441495734758279226654792)) (leaf 62129856913511))) (.fork (.fork (.fork (leaf 4424137) (leaf 141304358985919)) (leaf 473711993635)) (.fork (leaf 57449295) (leaf 99517815234611))))) (.fork (.fork (.fork (.fork (.fork (leaf 599) (leaf 124801751244899)) (leaf 43219853397)) (.fork (.fork (leaf 4506085) (leaf 1049843277800703140339202981928)) (leaf 57731273482311))) (.fork (.fork (.fork (leaf 4407731) (leaf 141303956185305)) (leaf 464718308107)) (.fork (leaf 56515293) (leaf 92919001325703)))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 134702591025205)) (leaf 437334549187)) (.fork (.fork (leaf 54483429) (leaf 1163737994057491022557568221270)) (leaf 68725987057741))) (.fork (.fork (.fork (leaf 4456849) (leaf 836910939368709853920291733522)) (leaf 26941189365801)) (.fork (leaf 58383297) (leaf 106115288703129)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 172) (leaf 119311441764505)) (leaf 41743278143)) (.fork (.fork (leaf 4489723) (leaf 990414902064898750246514917392)) (leaf 53332690001951))) (.fork (.fork (.fork (leaf 4342101) (leaf 139105067163771)) (leaf 461496689413)) (.fork (leaf 56154801) (leaf 83022725570691)))) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 132507057627309)) (leaf 52883652708)) (.fork (.fork (leaf 53565813) (leaf 1143928535577249675704961974350)) (leaf 66527500754985))) (.fork (.fork (.fork (leaf 4440493) (leaf 742796666782183246296282071052)) (leaf 476933612333)) (.fork (leaf 57842559) (leaf 103915996946589))))) (.fork (.fork (.fork (.fork (.fork (leaf 643) (leaf 128108474212521)) (leaf 46843117578)) (.fork (.fork (leaf 4530727) (leaf 1084509830141125496230477217846)) (leaf 62128917192721))) (.fork (.fork (.fork (leaf 4407779) (leaf 141304224751857)) (leaf 470490374939)) (.fork (leaf 57072417) (leaf 96218610196615)))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 136904835670185)) (leaf 450892194535)) (.fork (.fork (leaf 54876693) (leaf 1238016210762704572061983604852)) (leaf 68727732084845))) (.fork (.fork (.fork (leaf 4465183) (leaf 871577492225609516479488393296)) (leaf 40134925950981)) (.fork (leaf 58384727) (leaf 112707257376845))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122) (leaf 119309428007063)) (leaf 40132468775)) (.fork (.fork (leaf 4489629) (leaf 945862961526514563876414799934)) (leaf 53332287348821))) (.fork (.fork (.fork (leaf 4309361) (leaf 138005152948451)) (leaf 457066963705)) (.fork (leaf 55974555) (leaf 72020360470531)))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 132505178595533)) (leaf 51809779796)) (.fork (.fork (leaf 5218380) (leaf 1138976170883397857448144502860)) (leaf 66526426865737))) (.fork (.fork (.fork (leaf 4424185) (leaf 673482905652448238364382052364)) (leaf 475322802985)) (.fork (leaf 57645927) (leaf 101716973625397))))) (.fork (.fork (.fork (.fork (.fork (leaf 633) (leaf 125908377247941)) (leaf 44562194537)) (.fork (.fork (leaf 4522421) (leaf 1064700371882249584611597336622)) (leaf 61029942616163))) (.fork (.fork (.fork (leaf 4407759) (leaf 141303956283625)) (leaf 466329117457)) (.fork (leaf 56892171) (leaf 95118293082253)))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 136901614280857)) (leaf 444985893593)) (.fork (.fork (leaf 54680061) (leaf 1193447346517305449837751713954)) (leaf 68727329169461))) (.fork (.fork (.fork (leaf 4456905) (leaf 846815668756404478836625522710)) (leaf 34636831121435)) (.fork (leaf 58384693) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 575) (leaf 121509793849421)) (leaf 42686259806)) (.fork (.fork (leaf 4506025) (leaf 1010224360840220446634527490072)) (leaf 56630687899719))) (.fork (.fork (.fork (leaf 4366867) (leaf 140204578857083)) (leaf 463107498759)) (.fork (leaf 56335047) (leaf 87421576536091)))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 133606435217507)) (leaf 54225993848)) (.fork (.fork (leaf 53926305) (leaf 1158778375661147563935220793428)) (leaf 66528440279095))) (.fork (.fork (.fork (leaf 4440533) (leaf 767577834835439091427274276902)) (leaf 11545476112387)) (.fork (leaf 58039191) (leaf 106113677893785))))) (.fork (.fork (.fork (.fork (.fork (leaf 655) (leaf 130307497500845)) (leaf 48856629288)) (.fork (.fork (leaf 4555257) (leaf 1119166712108022117865006071876)) (leaf 62129454243881))) (.fork (.fork (.fork (leaf 4424089) (leaf 141304358510783)) (leaf 472101184289)) (.fork (leaf 57252663) (leaf 97318524526737)))) (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 136905641205941)) (leaf 452637237995)) (.fork (.fork (leaf 55401045) (leaf 1267728283010415679234809266304)) (leaf 69825498701855))) (.fork (.fork (.fork (leaf 4473269) (leaf 911196409186092210184164016176)) (leaf 52229017165851)) (.fork (leaf 58384765) (leaf 114912724033613)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44) (leaf 118210990497927)) (leaf 39058595863)) (.fork (.fork (leaf 4473337) (leaf 935920755438411884356153589818)) (leaf 53332287332425))) (.fork (.fork (.fork (leaf 4301323) (leaf 138005018599603)) (leaf 455724622579)) (.fork (leaf 55827081) (leaf 72018749857795)))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 132505178579089)) (leaf 51004375112)) (.fork (.fork (leaf 5021748) (leaf 1134023806189564056888371396682)) (leaf 65427854876711))) (.fork (.fork (.fork (leaf 4424153) (leaf 141304358985967)) (leaf 473980461859)) (.fork (leaf 57613155) (leaf 100615582834823))))) (.fork (.fork (.fork (.fork (.fork (leaf 615) (leaf 125906229502117)) (leaf 43756789853)) (.fork (.fork (leaf 4522397) (leaf 1054795642494563965795006758954)) (leaf 61029808365607))) (.fork (.fork (.fork (leaf 4407743) (leaf 141303956250857)) (leaf 466060649233)) (.fork (leaf 56548065) (leaf 95115071037483)))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 134705544192197)) (leaf 443375084243)) (.fork (.fork (leaf 54516201) (leaf 1168690358751333830316596461656)) (leaf 68726792233005))) (.fork (.fork (.fork (leaf 4456873) (leaf 841863304062557166928214392852)) (leaf 34636696870927)) (.fork (leaf 58384681) (leaf 107211444477955)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 250) (leaf 121506840682651)) (leaf 42548682827)) (.fork (.fork (leaf 4497955) (leaf 1010214688548219814063071363096)) (leaf 56628540153895))) (.fork (.fork (.fork (leaf 4358453) (leaf 140204577906811)) (leaf 461765157637)) (.fork (leaf 56187573) (leaf 85214231765019)))) (.fork (.fork (.fork (.fork (leaf 4227369) (leaf 132507191861423)) (leaf 53689057392)) (.fork (.fork (leaf 53746059) (leaf 1153833264669796396540917596242)) (leaf 66528037642343))) (.fork (.fork (.fork (leaf 4440517) (leaf 762606125262424593148619816980)) (leaf 478410187567)) (.fork (leaf 58006419) (leaf 105015105871919))))) (.fork (.fork (.fork (.fork (.fork (leaf 649) (leaf 130303738617901)) (leaf 47380054034)) (.fork (.fork (leaf 4538777) (leaf 1104319288879598739917588643902)) (leaf 62128917192781))) (.fork (.fork (.fork (leaf 4407803) (leaf 141304224768237)) (leaf 470758843163)) (.fork (leaf 57105189) (leaf 97318390243373)))) (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 136904835899593)) (leaf 452368769771)) (.fork (.fork (leaf 55040553) (leaf 1247918824308831417896466317432)) (leaf 69823216672799))) (.fork (.fork (.fork (leaf 4473257) (leaf 911196409186092210183895384112)) (leaf 48934106603593)) (.fork (leaf 58384753) (leaf 113809185431687))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 133) (leaf 119311307448473)) (leaf 40669405231)) (.fork (.fork (leaf 4489677) (leaf 990405230067978467210733617168)) (leaf 53332689936415))) (.fork (.fork (.fork (leaf 4325753) (leaf 139103053652125)) (leaf 457335431929)) (.fork (leaf 56007327) (leaf 76425118900227)))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 132506789388457)) (leaf 52212482138)) (.fork (.fork (leaf 53002939) (leaf 1138976170883411369896696709196)) (leaf 66526963769429))) (.fork (.fork (.fork (leaf 4432411) (leaf 732911281978543932467369525284)) (leaf 476665144109)) (.fork (leaf 57809787) (leaf 101717107974297))))) (.fork (.fork (.fork (.fork (.fork (leaf 639) (leaf 128106595147973)) (leaf 45501833335)) (.fork (.fork (leaf 4522489) (leaf 1074605100974805312646807699506)) (leaf 62125695672361))) (.fork (.fork (.fork (leaf 4407767) (leaf 141304224686273)) (leaf 467671458581)) (.fork (leaf 56924943) (leaf 96214716899371)))) (.fork (.fork (.fork (.fork (leaf 4260209) (leaf 136903762026649)) (leaf 447939044063)) (.fork (.fork (leaf 54843921) (leaf 1208304440598833875863278780520)) (leaf 68727732019293))) (.fork (.fork (.fork (leaf 4456953) (leaf 871577492225609516479219892256)) (leaf 37933755179011)) (.fork (leaf 58384713) (leaf 110511187370119)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 583) (leaf 121510330736797)) (leaf 42951385169)) (.fork (.fork (leaf 4506057) (leaf 1020129090227928585098253926428)) (leaf 56631493189671))) (.fork (.fork (.fork (leaf 4407723) (leaf 141303419347177)) (leaf 464449839883)) (.fork (leaf 56367819) (leaf 89619258433539)))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 134702322458677)) (leaf 54628696190)) (.fork (.fork (leaf 54303183) (leaf 1163737993836125587323841855574)) (leaf 68723570810925))) (.fork (.fork (.fork (leaf 4440549) (leaf 827006209981051255601953816590)) (leaf 22541129293829)) (.fork (leaf 58203051) (leaf 106114751766697))))) (.fork (.fork (.fork (.fork (.fork (leaf 673) (leaf 132503030833297)) (leaf 49796268086)) (.fork (.fork (leaf 4972590) (leaf 1129071441200555326253214793800)) (leaf 62129722466349))) (.fork (.fork (.fork (leaf 4424105) (leaf 141304358969537)) (leaf 472369652513)) (.fork (leaf 57285435) (leaf 99516339658901)))) (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 138004481728683)) (leaf 454113813233)) (.fork (.fork (leaf 55433817) (leaf 1267728283084220669928156954752)) (leaf 69826572574823))) (.fork (.fork (.fork (leaf 4473301) (leaf 931005867666333555936184696888)) (leaf 53328528793617)) (.fork (leaf 58399683) (leaf 114912724066501))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26) (leaf 118207768879239)) (leaf 38655893521)) (.fork (.fork (leaf 4473321) (leaf 931005867666333557036501762104)) (leaf 53331750412365))) (.fork (.fork (.fork (leaf 4292991) (leaf 138004750229731)) (leaf 455590388467)) (.fork (.fork (leaf 55810695) (leaf 2832537685053138941085243776625896084418019386)) (leaf 69827109511271)))) (.fork (.fork (.fork (.fork (leaf 7129) (leaf 132504104607917)) (leaf 50601672770)) (.fork (.fork (leaf 5014111) (leaf 1129071441495734758279360872520)) (leaf 65427854778423))) (.fork (.fork (.fork (leaf 4424149) (leaf 141304358985951)) (leaf 473846227747)) (.fork (leaf 57465681) (leaf 99517816152117))))) (.fork (.fork (.fork (.fork (.fork (leaf 601) (leaf 124802288115811)) (leaf 43488321625)) (.fork (.fork (leaf 4522393) (leaf 1049843277800734667185862017064)) (leaf 61029808201775))) (.fork (.fork (.fork (leaf 4407735) (leaf 141303956250817)) (leaf 464852542219)) (.fork (leaf 56531679) (leaf 95111044505643)))) (.fork (.fork (.fork (.fork (leaf 4243795) (leaf 134705544077493)) (leaf 437468783299)) (.fork (.fork (leaf 54499815) (leaf 1163737994057491022557568614486)) (leaf 68725987057749))) (.fork (.fork (.fork (leaf 4456857) (leaf 841863303177095435342177665044)) (leaf 29140078338053)) (.fork (leaf 58384657) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 120407060602907)) (leaf 42414448713)) (.fork (.fork (leaf 4489729) (leaf 990414902064898750246649167888)) (leaf 56628003282983))) (.fork (.fork (.fork (leaf 4342103) (leaf 139105067229307)) (leaf 461630923525)) (.fork (leaf 56171187) (leaf 84122371432583)))) (.fork (.fork (.fork (.fork (leaf 4227361) (leaf 132507057823917)) (leaf 53286355050)) (.fork (.fork (leaf 53582199) (leaf 1143928535577249675705230409806)) (leaf 66527500755017))) (.fork (.fork (.fork (leaf 4440501) (leaf 757673105447744466510940487698)) (leaf 478275953455)) (.fork (leaf 57990033) (leaf 105015105675311))))) (.fork (.fork (.fork (.fork (.fork (leaf 645) (leaf 129207986053219)) (leaf 47245819920)) (.fork (.fork (leaf 4538769) (leaf 1084509830362490931463398277174)) (leaf 62128917192777))) (.fork (.fork (.fork (leaf 4407799) (leaf 141304224768221)) (leaf 470624609051)) (.fork (leaf 57088803) (leaf 97318389293101)))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 136904835899561)) (leaf 451026428647)) (.fork (.fork (leaf 55024167) (leaf 1242968575345848894931856703606)) (leaf 69823216607263))) (.fork (.fork (.fork (leaf 4473241) (leaf 911196409186092209084383756336)) (leaf 48933703852041)) (.fork (leaf 58384737) (leaf 112711552966797))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 119309428072601)) (leaf 40266702889)) (.fork (.fork (leaf 4489665) (leaf 965653078595662189055595044870)) (leaf 53332555767885))) (.fork (.fork (.fork (leaf 4325729) (leaf 138005287166179)) (leaf 457201197817)) (.fork (leaf 55990941) (leaf 72022507954179)))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 132506789159081)) (leaf 51944013910)) (.fork (.fork (leaf 5218911) (leaf 1138976170883411369896294056012)) (leaf 66526963769417))) (.fork (.fork (.fork (leaf 4424193) (leaf 713101823203226734181090525200)) (leaf 475457037097)) (.fork (leaf 57662313) (leaf 101716973658265))))) (.fork (.fork (.fork (.fork (.fork (leaf 635) (leaf 127008827564131)) (leaf 45099130993)) (.fork (.fork (leaf 4522433) (leaf 1064700371882249584611865968782)) (leaf 62125695672337))) (.fork (.fork (.fork (leaf 4407763) (leaf 141303956300009)) (leaf 467537224469)) (.fork (leaf 56908557) (leaf 95119231787051)))) (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 136903761928345)) (leaf 445120127705)) (.fork (.fork (leaf 54696447) (leaf 1198399711211152762293703704676)) (leaf 68727597867061))) (.fork (.fork (.fork (leaf 4456945) (leaf 871577492225609515379708264480)) (leaf 34638307647519)) (.fork (leaf 58384695) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 577) (leaf 121510062301261)) (leaf 42817151055)) (.fork (.fork (leaf 4506029) (leaf 1010224360840251973481186525208)) (leaf 56630687948871))) (.fork (.fork (.fork (leaf 4407687) (leaf 140204713140347)) (leaf 463241732871)) (.fork (leaf 56351433) (leaf 88521223381137)))) (.fork (.fork (.fork (.fork (leaf 4227441) (leaf 134702322065461)) (leaf 54494462076)) (.fork (.fork (leaf 53942691) (leaf 1158785629363652716748094996564)) (leaf 66528440279127))) (.fork (.fork (.fork (leaf 4440547) (leaf 812149115899509319876720771140)) (leaf 18144022454295)) (.fork (leaf 58186665) (leaf 106114751766673))))) (.fork (.fork (.fork (.fork (.fork (leaf 665) (leaf 131404458745903)) (leaf 49259331630)) (.fork (.fork (leaf 4563499) (leaf 1129066605497276867736515969096)) (leaf 62129454243913))) (.fork (.fork (.fork (leaf 4424093) (leaf 141304358904001)) (leaf 472235418401)) (.fork (leaf 57269049) (leaf 99513654485043)))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 137997233135739)) (leaf 453979579121)) (.fork (.fork (leaf 55417431) (leaf 1267728283084202655529647472768)) (leaf 69826438291503))) (.fork (.fork (.fork (leaf 4473289) (leaf 911196409186092210184164016208)) (leaf 52232641437727)) (.fork (leaf 58384767) (leaf 114912724066449)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 118211393151111)) (leaf 39729766433)) (.fork (.fork (leaf 4489617) (leaf 940910596906454227163330347068)) (leaf 53332287348809))) (.fork (.fork (.fork (leaf 4309289) (leaf 138005018599635)) (leaf 455858856691)) (.fork (leaf 55958169) (leaf 72019286728707)))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 132505178579145)) (leaf 51407077454)) (.fork (.fork (leaf 5021876) (leaf 1138976170440675999679115264076)) (leaf 65427989127267))) (.fork (.fork (.fork (leaf 4424165) (leaf 141304358985975)) (leaf 475188568873)) (.fork (leaf 57629541) (leaf 100616656707719))))) (.fork (.fork (.fork (.fork (.fork (leaf 623) (leaf 125907840344261)) (leaf 43891023967)) (.fork (.fork (leaf 4522419) (leaf 1059748007188411278803332268172)) (leaf 61029808365639))) (.fork (.fork (.fork (leaf 4407755) (leaf 141303956283609)) (leaf 466194883345)) (.fork (leaf 56875785) (leaf 95115071070253)))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 134705812644067)) (leaf 443509318355)) (.fork (.fork (leaf 54663675) (leaf 1183547452611514839355532492894)) (leaf 68727060930605))) (.fork (.fork (.fork (leaf 4456897) (leaf 846815668756404478836625424406)) (leaf 34636696870935)) (.fork (leaf 58384685) (leaf 109411004637315)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 569) (leaf 121509793800269)) (leaf 42682916941)) (.fork (.fork (leaf 4506001) (leaf 1010224359954776731096469012504)) (leaf 56628540203047))) (.fork (.fork (.fork (leaf 4358455) (leaf 140204578791547)) (leaf 462973264647)) (.fork (leaf 56318661) (leaf 85218258313243)))) (.fork (.fork (.fork (.fork (leaf 4227413) (leaf 133606032564323)) (leaf 53823291506)) (.fork (.fork (leaf 53762445) (leaf 1153833264669805403740172337234)) (leaf 66528305913909))) (.fork (.fork (.fork (leaf 4440525) (leaf 767577834835439091427274178582)) (leaf 7147429601283)) (.fork (leaf 58022805) (leaf 105015105904687))))) (.fork (.fork (.fork (.fork (.fork (leaf 653) (leaf 130306960629957)) (leaf 48453926946)) (.fork (.fork (leaf 4555249) (leaf 1109252612881106658073752371264)) (leaf 62128917192783))) (.fork (.fork (.fork (leaf 4424081) (leaf 141304224768245)) (leaf 470893077275)) (.fork (leaf 57236277) (leaf 97318390276241)))) (.fork (.fork (.fork (.fork (leaf 4276563) (leaf 136905372803273)) (leaf 452503003883)) (.fork (.fork (leaf 55056939) (leaf 1252872095844639916863203786938)) (leaf 69825364418591))) (.fork (.fork (.fork (leaf 4473267) (leaf 911196409186092210184163819568)) (leaf 52228882915343)) (.fork (leaf 58384761) (leaf 113812943986823))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 154) (leaf 119311441666201)) (leaf 41206341687)) (.fork (.fork (leaf 4489713) (leaf 990414901474535384244131266576)) (leaf 53332689952847))) (.fork (.fork (.fork (leaf 4334095) (leaf 139105066262651)) (leaf 460154348287)) (.fork (leaf 56138415) (leaf 80823165411331)))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 132506789388489)) (leaf 52615184480)) (.fork (.fork (leaf 53188935) (leaf 1138976170883411369896697168012)) (leaf 66526963769431))) (.fork (.fork (.fork (leaf 4440477) (leaf 737863646672391243276268879882)) (leaf 476799378221)) (.fork (leaf 57826173) (leaf 102814874558491))))) (.fork (.fork (.fork (.fork (.fork (leaf 641) (leaf 128107132035271)) (leaf 45636067449)) (.fork (.fork (leaf 4522497) (leaf 1079557465668652625655670014100)) (leaf 62125695688749))) (.fork (.fork (.fork (leaf 4407775) (leaf 141304224751809)) (leaf 467805692693)) (.fork (leaf 57056031) (leaf 96216999387271)))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 136903762043033)) (leaf 448073278175)) (.fork (.fork (leaf 54860307) (leaf 1228109365533442170262822191216)) (leaf 68727732084829))) (.fork (.fork (.fork (leaf 4456961) (leaf 871577492225609516479488393248)) (leaf 40133315338245)) (.fork (leaf 58384725) (leaf 112706183635021)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 593) (leaf 124801482793059)) (leaf 43085619283)) (.fork (.fork (leaf 4506083) (leaf 1049828770395719859609753681960)) (leaf 57730333745161))) (.fork (.fork (.fork (leaf 4407727) (leaf 141303956054201)) (leaf 464584073995)) (.fork (leaf 56498907) (leaf 91819355463811)))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 134702322573365)) (leaf 435857973953)) (.fork (.fork (leaf 54319569) (leaf 1163737994057491022556762914902)) (leaf 68725718556749))) (.fork (.fork (.fork (leaf 4440565) (leaf 836910939368709852820780105746)) (leaf 25840603766799)) (.fork (leaf 58219437) (leaf 106114751783085))))) (.fork (.fork (.fork (.fork (.fork (leaf 679) (leaf 132503030833321)) (leaf 50064736314)) (.fork (.fork (leaf 4972718) (leaf 1129071441495703231432567619656)) (leaf 62129856897071))) (.fork (.fork (.fork (leaf 4424117) (leaf 141304358969585)) (leaf 473577759523)) (.fork (leaf 57432909) (leaf 99517413531813)))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 138004481728715)) (leaf 454248047345)) (.fork (.fork (leaf 55777923) (leaf 1267728283084220674326203465856)) (leaf 69826975162423))) (.fork (.fork (.fork (leaf 4473315) (leaf 931005867666333557035696324664)) (leaf 53331750395921)) (.fork (leaf 38118957065) (leaf 114912858317001))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h ori sub fit),(bLLLLR h ori sub fit)⟩,⟨(bLLLRL h ori sub fit),(bLLLRR h ori sub fit)⟩⟩,⟨⟨(bLLRLL h ori sub fit),(bLLRLR h ori sub fit)⟩,⟨(bLLRRL h ori sub fit),(bLLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bLRLLL h ori sub fit),(bLRLLR h ori sub fit)⟩,⟨(bLRLRL h ori sub fit),(bLRLRR h ori sub fit)⟩⟩,⟨⟨(bLRRLL h ori sub fit),(bLRRLR h ori sub fit)⟩,⟨(bLRRRL h ori sub fit),(bLRRRR h ori sub fit)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h ori sub fit),(bRLLLR h ori sub fit)⟩,⟨(bRLLRL h ori sub fit),(bRLLRR h ori sub fit)⟩⟩,⟨⟨(bRLRLL h ori sub fit),(bRLRLR h ori sub fit)⟩,⟨(bRLRRL h ori sub fit),(bRLRRR h ori sub fit)⟩⟩⟩,⟨⟨⟨(bRRLLL h ori sub fit),(bRRLLR h ori sub fit)⟩,⟨(bRRLRL h ori sub fit),(bRRLRR h ori sub fit)⟩⟩,⟨⟨(bRRRLL h ori sub fit),(bRRRLR h ori sub fit)⟩,⟨(bRRRRL h ori sub fit),(bRRRRR h ori sub fit)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr_0 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x75c2c481b30b0e06ec0e4858a8b1300040058003001e001c0098011070a0e1c1c4838b072a0e5c20f8421071a0e3c1ce83e507e60f3c2098017006e08c411a8237047208fc121824d029a053c130815102aa0564132826902c605a40b7817504ee05ec1418181031206440cc81a1053e06a40ff8595028e0ef41e881ab054e0a8412781a30336064c0c58183050a05f413e8279048205dc1ec83e102e2146c0b5826f0172038c0798165019a03c408a826b016a033c083810b04ce14740ad822502ae054c131825f0b12164416781d5039e07242c7845708b2094412982ad056a06ea2c7c00100160054001800f000e004c1c2838707120e2c1cb841f08460e341c7839d07ca0f3c2098231046a08dc11c823f048609340a6814f04c205440aa815904ca09a40b1816902de05d413b817b050606040c481910332068414f81a904ae15dc1608433038e09440e081bb0559164600883f3002e00bc02181ff03c20b540f9825d06f213bc27882fd043a08cc1ed85108b1300040058009002a000c0078007002600140088385070e0e241c582d7072e1084211838d071e0e741f283cf082608c411a8237047208fc121824d029a053c130815102aa0564132826902c605a40b7817504ee05ec1418181031206440cc81a1053e06a40d881b90b2a051c1e88593092a126424b84c10976141412b82530a6e013416182b307660f7c1ed805f057608ec119805104aa0b7c17e83310991164e000800b00120054001800f000a00441c2838707120e2c16c82ed072a0e5c1c6838f073a0f941f983cf0826005c1188235046e08e411f8243049a05340a7826102a205540ac826504d2058c0b4816f02ea09dc0bd8283030206240c8819903420a7c0ff8595028a051c1de83d108f6123c1ae8593043205241b2858903560a9c150824f03460d840cd82930326062c0c1828504fa09041ec83e10a36038c07880cf0a3a1074124836909ca141c03c808501011626000800b00120054001800f000e004c1c2838707120e2c1cb842108460e341c7839d07ca0f3c2098231046a08dc11c823f048609340a6814f04c205440aa815904ca09a40b1816902de05d413b804303fa077c0ec8595028a06cc0dd858b0392161c0eb82cb03ba16240f08499092e07cc0fb825704a6164416284bd097e072c15e824104aa0adc13e81bd050a06d40c1818b0326066c0d182a10b1e0aa417c824f06c20cd427845938002002c00480150006003c0038013000a00441c2838707120e2c1cb841f0842108c1c6838f073a0f941e78413007601041188235046e08e411f8243049a05340a7826102a205540ac826504d2058c0b4816f02ea09dc02181fd03be07642ca8145028e04f409f859304a6165c0dd82b50392073c0ea81db0b32068c15081ab0b0e075c16581dd0b12078424c84c703ea07dc12b8591058a08bc25e84bf08d2072c15e824104aa0adc13e8367065e0cfc0de828509f206d41578229067606b412882a30872109423c81a50aea0674076819501e2063406e828d0ad6109c12245998002002c001800f00220e141c3838907160b641768395071a0e3c1ce83e507e60f3c00b8037046208d411b8239047e090c0a6814f04c205440aa815904ca09a40b1816902de05d413b817b050606040c4819103fe16540a28147077a0f440cd82930326062c0c1828504fa09041ec83e107be146c07180f301e20454067810b0a3a14dc112841d0972092412e836905a607bc27245978002002c00a8003001e001c0098011070a0e1c1c4838b072e107c1c6838f073a0f941e78413002e08c411a8237047208fc121824d029a053c130815102aa0564132826902c605a40b7817504ee05ec1418181031206440cc81a1053e06a40ff8595028e0ef41e881b3055a06ac12882a108ae068c0cd81930316060c142827d04820f641f083df0a3602e407980cd022a02d40858577098214da2c9c0010016002400a8003001e001c009800500220e141c3838907160e5c20f8423071a0e3c1ce83e5079e104c00b802f007608c411a8237047208fc121824d029a053c130815102aa0564132826902c605a40b7817504ee05ec1418181031206440cc81a1053e06a40ff8595028a051c17183bd092e1164219858904ba095c12881d7055a0b0c0dd81c90382162c0e382bb03560a9c16082a1049e075416481a303b6066c1698193051e079c0fa81f7031616440c1828b08d20a1413e824107b2164c251851b07460e941d68255024613dc27c8131066e08741998229023a091c12283f70a8516560a181408b27000400282d706ba1644251825506ce0cbc2684591800e09641b58501068e13f22c3c0070026108c0e882c30396161c12b458f8012005400380130846010c0fe81df03b207742c481e1093207cc0fc8257058a0b0c0e582bd05960adc0de81b50552093c1b0850709d60dac19a8259097e09522c6c009002a001c0098423008607f42c281cb0b0e0adc12b81bd058606d40eb82a903ba0b4412781e105aa096c0f9849b04ba0de427683ef09dd162e0038013083e10840e182b5037a094c157843304a116260048015008607f40ee82d105aa096c23d825c8b0f001c009841f0842115c22c825104a60abc15b81bc8b0b002400a80070026108c02181fd03be07640e882c503ae095c168849304b5) (q (ReplayFast.packedGroup 4 0x10841c6838f073a0f941e78413003e08c411a8237047208fc121824d029a053c130815102aa0564132826902c605a40b7817504ee010c0fe81df0b2a164c2c281cb0b12126c2488253056e06f40da81ad054606940ce8195031a06141438591048209f413f828504f2060c0bb818b02e2064c0b5819b02ca068c13582a104ce06ac154815b0366093c0ab81bb02a6162c13181c9057a097c2c381d7059607740f082d503e607ec12e83790b1e081c1cd84ed0b1a08cc0a483310432095409e84b106e60dec12c83830a11163e000800b00120054001800f000e004c0088385070e0e241c58395072e10841c6838f073a0f941f983cf0826005c00e8231046a08dc11c823f048609340a6814f04c205440aa815904ca09a40b1816902de05d413b804303fe07f40ef8595028e0ef41e885930b0a072c2c4848d0936124412982b7037a06d40d682a3034a06740ca818d030a0a1c2c8824104fa09fc1428279030609cc0c581930336068c14d82a103560aa40d9824f0376162c0e4858703ae0b2c0ee81e105aa07c40fb825d06f2147406780f101c6145c28d83c508060814234823d049609641bf84e7064213fa2c8c003001e00441ca83f3002e07fc2ca8147077a0f442c4848d07b20f8428d851d01c603c40674589808607f42c9825b05a2) (ReplayFast.packedGroup 0 0x2002c00480150006003c0038013070a0e1c1c4838b072e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_0 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_0).2 = 0x20000000101002000000001002200008100000080010000010500010081000220 := by rfl
theorem last_0 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000101002000000001002200008100000080010000010500010081000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_0 ok_0
set_option maxRecDepth 65536 in
private def pr_1 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x16d42d682450516062c0c9819b03460a840d581b30376166c0eb82cb03ba09640f082d506a207dc12e838309fd16d6000800b0006003c003801300220e541cb841f08560e741f283f30826007c126859f028e0ef41e885a3031206440cc81a1053e06a41288569055e0ab405882a70376033412782b50176072428e82c3040e075c2c681dc8b5b00442cf8147084a109c2d645af801200540038013000a108402181fd0b5e06cc0dd859d03ae077416881e105aa07d412e847b0b0a096c2488253056a0af412a8339065a0cf41be84f88b5f00040058009002a000c007800700260e2c1788397083e108421183e50826090c12685a3031206440cc81a1053e06a42c881c70b4a0a0c0d582a70542093c0d1819b0526064c147818b03060a2c14282450b5e094415681bb0b6a123c24984910b0a095c12982c1056a075415e85ab03b516d6001800f00220bc41ca839707e6104c00b8037049a07fc2cf8147077a0f442d18189032206640d0829f035216440e381cd03a616cc1ec85b101c6048c0788131019e036408e851d044a106c20b853b07ee091c181830d09e201ac0f9807103c2019c2d382cd059e16ac0ea81cf057516ce000800b0006003c0088385070e0e2416e838d071e0e741f983cf002e08c411a8237047e05340ff859f028e0ef4120857d04fa044c0978277022a04c40ba80f3022e05bc0b4816302be099c0ad815702a6098c12f823307360fec28b83910a1d16be00a8003001e001c0098011072e108c1e78413049a167c0a385a3031206440cc81a1053e06a42c881c7087210cc22b8425084e095c16081d503b616bc2bb80b5019a02e4065857d0b63005c0ff859f028e0ef41ec83e10a3516be00a8003001e00441ca839707e6104c00b801f049a07fc2cf8147077a0f442d18189032206640d0829f0352164424684b70b5a16ac15d82c303ae07742c682070a3a033c07880e301de146c1f084690af516b6003801305e2107c00b81ff089e111c2b5854101ba03c407445ab8006001c002859f028a0b8c12a8339065a0cf419a858f09e60c941a2805b011207d402f808f05a6013c045825d06f213b417485088b53001c009841f084206cc15781bb04a20ad421982528b4f00142cf8145028e0ef412d835d06ca0d84283845b06d2092420e84010ab51696000800b0006003c0088385070e0e2416e8395071a0e3c1ce83f3079e005c1188235046e08fc0a6814f04c205440aa815904ca05740b0816702da05cc13a81ff0b3e051c1de83d102f609ec13b824102ea0f641f0816f0a3605a407180f302c603c408a815f019e041c133851d02b6055c0a9826304be08cc1ed85110a1a106c1d78149027e08622d1c0010016000c0078011070a0e1c1c4838b05ba0bc41c6838f073a0f941f983cf002e08c411a8237047e090c0a6814f04c205440aa815904ca05740b0816702da05cc13a8179050207fc2cf8147077a06041448283048a05ec13d8277048205d41ec83e102de146c0b480f302c604540af810704ce056c0ab815304c6097c11983db07f614422c8c1b10b2206e22d0c00100160054001800f002600140088385070e0e241c582dd05e20e5c1c6838f073a0f941f983cf0826005c1188235046e08fc121824d029a053c130815102aa0564132815d02c2059c0b6817304ea05e414081ff0b3e051c1de83d1091212142c581a9053e06840cc8191031206041448283048a05ec13d8277048205d41ec83e102de146c0b480e301e6058c078811502be034c08382670a5e056c1da815702a6098c12f823307f614422cfc143028116760038013083e108421181d10396166c12984590866095c12882c3055e07240e181bc8b37001c009841f08460adc15a81bd03920abc161825108ae095a2ccc009002a000c007800700260bc41cb841f0842104c00b824d03fe125c2628253056a06ec0d982ad0356094415081a30336064c0c5828b048a111c213844f0a8215bc07d8115021d165e00480150006003c0038013072e10842098017049a07fc23d825d092e131c26182530b2a11a425f8255057a0ad40dd81b303560a9c150824f03460a641b084eb09de066c1878311051e091c1258403080e14642af80b9019a02b22cac25906d613f22c9c009002a001c009841f0842010c244848b0926126422b8459090e162c12882530392073c0ea81db0b260abc0de82b7039607442c281d708f6077416a825c8b27002400a8003001e0bc41cb8413007209340d582a70542093c0d182990b1a066c14982cf03260a3c12d818b08f60d84145825d048a0b4c0f981f909d613bc283830f044e0c441b48247049609241fb841d0802156c2b180c3019a02b22c8c0070026107c21081c1056606ec12982ad086609422c7c005007a08ac19c833d066a13342798073010a01f22c6c04303c20b540f9825d06f213bc1f784ec8b17001c009841f0842115c22c825104a60ab415a81ba8b1300040058003001e0e141c3838907160e5c1c6838f073a0f941e78413046208d411b823f048609340a6814f04c205440aa815904ca05740b0816702da05cc13a81c905760ad412a81bb095a06cc12082a704f60a7c14181a1030206640c881888b0f075c16482c304b20aec25882548b0b002400a80070026108c02181fd03be07640e882c503ae095c168849304b5) (ReplayFast.packedGroup 6 0x104c00b801f049a010c0ff81fd03be07642cf8145028e0b8c1de83d10b4606240c8819903420a7c2d78499092e126c12b8253058a072c15b81bd099a134419283ab09f2133c12a8597008a0af4103805f0b52146c02981ab01c6132c15080f106c2068c0678507052614741b4841d049116b6002859f028a0b8c18982e109991616000800b00120054001800f000e004c008838b05e20e5c20f842108460f94209803b0486093402181fd03be07642cf81470b4606240c8819903420a7c0d485910b4a0a0c2d78499092e131c12b8253058a072c15b81bd04520ce41a8825505760af416182b50b520b2c0dd81ab04b20ab4150846904a2068c21c842508f2066c2ba819301da062c078828b01ba0914213856a8b37002400a8003001e001c0098005072e108c209824d0b3e051417185a3031206440cc81a1053e06a42c885a103aa16bc24c849b04ae077416781d704b60b0c15d825506720cfc1b384cd09f201cc042807c8b5f00040058009002a000c007800500220e141c3838907160b6417682dd05e20e541cb838d071e0e741f283f3079e104c00b8027006e08c411a8237047e090c126814d03fe167c0a28147077a0f442d18189032206640d0829f0b4a0a0c2d081d503b616bc0a48219027a04fc18982e10b3616142d681d70b3a06ac15382a1049e068c0cd82930326062c0c1828b050a09140be85b304f20f641f085b107be038c07980f1022a033c083810b0a3a14dc112841d04220f4c1f182490a1a08cc12f826302a6055c0ad826702be058c0b4816f04e608f42c482cf04b611ec1b4825d09ca07bc16945a18006003c0038013072e108c209824d0b4606240c8819903420a7c0d48591038e073c16081c90b42095a2c4c04303c20b540fd825d06f60de41bf85088b0b002400a8003001e001c0098005072e10842118413049a010c2cf814505c6168c0c481910332068414f848d091e124c24884b50b0a095c12981cb056e06f42c481d703ba078416a81e503f60974266837306f60d1c19c850904aa0de415e824f0b520a9a2c4c0010016000c007800700260014008838b05e20e5c20f83e507e6104c00b802f048609340ff859f028a0b8c2d18189032206640d0829f035216442d282830b3a0b0c0d582a703920aec150824f056a09540d181bb06720cfc0cd82ad099a064c147825100e6062c042828b00fa091427a8427043a0cdc2a5824701ae0fdc07880e90a75166e00480150006003c0038013000a00441cb84210846104c01e824d0b3e051417185a3031206440cc81a1053e06a42c881c704561144220859b09261244258825704a60b040ea81db0b1207742c38351099a021c0f2808f05a6023412e838309fd1626001800f000e00141cb8413049a010c0fe81df0b3e051417185a3031206440cc81a1053e06a42c881e105aa07940fd825d099a0dcc1bd834706a2142412c83790596093c16185888b3700040058003001e001c009800507160bc41cb841f07ca104c121824d0086167c0a282e30b4606240c8819903420a7c0d485a5050616b40eb859d03560a9c150824f0346066c0c9818b03060a2c1428245088e166c12882ad037616d40f082d503ca07ec12e84cd06f20dcc1bd83470a1116d6000800b00120054001800f000e004c0028011072e108c1c683e507e6104c015803b049a167c0a2814705c6168c0c481910332068414f81a90b6a095c244848b08b2162c0e481cf03aa0b240ed82cf04b611ec12e82d303ca1334114835104b211a425185750b5603240768105082a03340788115014e035c087854d0ade085422a85448b6b002400a8003001e001c009800500220e5c21083f3082600ec126859f028a0b8c2d18189032206640d0829f035216440e382c10586075416481c903b60b3c15a825b04a611ec241847f04ba0b4c0f284cd04520d442b7825901d6128c07885ab01ae10542a645af8002002c00480150006003c0038013000a00441c582f1072e108c1f28413002e090c12681ff0b3e05142d18189032206640d0829f035216440e385a5050616bc22885b50b5a075c2ce81ab054e0a8412781a303360a4c0c9818b03060a2c1428245088e164c0e485a104ae0b040ea82c903b61634167825b08f60d741b2836104ba0b4c0fc85a70a0e03641b4836b01e2092412c80e9080211dc2a045938002002c00480150006003c0038013000a0e2c1cb842307ca104c00f8243049a167c0a28147077a168c0c481910332068414f81a90b4a0a0c0e782c303aa0b2412b81db0b1a0b3c12d847b06ba0d941b0825d0b260b4c10381f90b56141c251836b04b1163600f804303c20b542c681f704ba081c2d584a304b20d441c184fe8b5700040058003001e00441c2838707120b741c6838f073a0fcc1e78017046208d411b823f029a07fc2cf8147077a090413e827702ea05bc0b4816302be099c0ad815702a6098c12f8233087a14440838117022a04c4079812f0a3611a42bf459b802a000c007800700260bc41e78413002e07fc2198457084e113c2bb8541016a0334060459d836616740dd45ad8012005402181fd03ba0b4416a825b08f609722dac0010016002400a8003001e001c009838b05e20e5c210842307ca104c121824d008607f40ef85a5050612342478493092212dc258858504ae094c0e582b7037a)) (q (ReplayFast.packedGroup 4 0x98c0c18153050a055c13e815b04ee099c0ba815f02de05a40b1459f8012005402181fd03be167c0a285af0936164425f81d705960774168825903c2096c1a881f70b29164600480150006003c0038013000a0e5c2118413049a167c0a285a3031206440cc81a1053e06a42c885a103aa16bc24c849b04ae16142d681dd059e075c12d859d05860d7415382bb049e095419683670b1e052410c813d0626166a2c7c0010016001c009800500220e141c482d70842167c0a282e30b1e0cd4189832509ee016c036805f00e2011403084d10756133a2d6c009002a000c0078007002600141cb842308260934021859f0b4606240c8819903420a7c0d485910b5e126412b81e105aa07940f381f303ea07dc0fc85ad027a08640a485b30b3a0b0c15382bb049e0954196833d066a13ca2d9c009002a000c0078007002600140088395072e108421183f30826005c00f824d008607fc0fe81df03b2167c0a28147077a0f442d18189032206640d0829f0b5e126424b849b04ae094c16281cb056e06f40eb82cb05a2096c1ae859506ca11a42d9832d04aa165c15e82070b52146c0d582a701c60a8412780f103460d8406782930a0e14741b4841d049116ce000800b00120054001800f000e004c0028011070a0e2416b82dd072a0e5c210842307e6) (ReplayFast.packedGroup 2 0x2002c00480150006003c003801300220e141c3838907160b741cb8423071a0e3c1ce83e5079e104c01e8231046a08dc11f8243049a05342d18189032206640d0829f0352169414185af0932095c2c8822b08a212ec120859f0b3a0b0c0d581c9054216640d1843d033608cc0c9825f0316)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_1 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_1).2 = 0x20000000101002000000001002200008100000080010000010500020081000220 := by rfl
theorem last_1 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000101002000000001002200008100000080010000010500020081000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_1 ok_1
set_option maxRecDepth 65536 in
private def pr_2 : ReplayFast.Prog := (q (ReplayFast.packedGroup 5 0x12dc2c7458d8016001400883a10b2a051c1de83cb07a20efc2c2839f0a32038c07880d1087e16341d585908b37002c00a801300220e842ca8147077a0f2c1e883bf0b0a0e7c28c80e301e2034c24484850a5d161600a8013002216540a383bd07960f441df85850b3612142c4459b8b2a05140a3859b0b2e161c22f83c10b31161e000800b002a000c007800700260014008842b071a0e741f283a107e60f3c209802b007a16540a28147077a0f2c1e883bf0b0e14bc28d851908b6105420183910b3a08ac21f84510a3e02f407280f5019a03c408a809d013e029c05880b501a2035c08781130b1a11f41d5858b0aee15a42c9820d098a119c232814b0ade085c2248549042a15122cec0010016000c007800700260044215838f07ca0e842098031006600ec2ca8147077a0f2c1df859d019603bc08980cd01e2045405580d901be03d408185210452119c254856d0ae210041108559043e155a2cec011074216540a383cb077e163c2bc80b10952033405e85208b2f00441d08595028e0f2c1df80bf01a6033407880b101ca03bc28f8521087e165a2cdc0010016002400a800700260044215839d07ca0e842ca8147077a0f2c1e883bf0936124425b859b0a5e02fc06980cd01e202c407280ef0ad21484239844d0af5166e2ca8145028e0f042cc458580220e842ca8147077a0f2c1df83d907ba146c28f8123026204622ccc0010016002400a8003001e001c009801108560e3c1ce83e507420f3c2ca8147077a0f2c1e883bf0b3214b41e28519017203cc0918585019a045409880b10226046428f843f0b2e126c248857b08e615a22ccc0010016002400a800700260044215839d07ca0e842ca814707960efc0508127019a04c405e80cb023e147c290843f0b2e126c248857b08e615a22cbc0010016002400a8007002610ac1ce83e50afa15e424b84730ad116560a181408b270054001800f00260f3c209852f0b1212dc2c7858d08fa162c2bb84c5098214a22c8c001001600540038013002210ac1ce83e507420fcc1d8839f0a3202e407180cd01e2027405880d101a6162c2938481087215a424484850a5d163e000800b00120054003801308560e741f2857d0af2125c23c85688b1b00441f9843f08a2149a2c5c00100160054001800f00260e341ce83cf08fa14922c4c009002a004c1d084890926126429780d301e2039407785210afe12942be4587802a00441d080e301e6048c07881150262034c08981190a5e148428f84b709520f7421f85788b0b000400580150006003c009838f073a0e841e780b901c6048c06680f10262028406981190a5e148424283c70a59) (q (ReplayFast.packedGroup 2 0xf1c1cf85190172038c07980cd01e2045405280d30216166c297858d07b20f7429b84c1042214d22cdc0010016000c007838f073a0e841e78595028a051c1de83cb0b0a0f1c1cf851901720334050859b078214b22c6c00b002a0e842ca8147077a0f2c2c2839f0a3202e407980cd022a02c4089859b0b1a) (ReplayFast.packedGroup 1 0x160054001800f00220e641d083cf004e16540a383bd07960f441df85850762)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_2 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_2).2 = 0x20000000101002000000002002200008100000080000000010000010081000000 := by rfl
theorem last_2 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000101002000000002002200008100000080000000010000010081000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_2 ok_2
set_option maxRecDepth 65536 in
private def pr_3 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x230415)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_3 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_3).2 = 0x2000000000000000000000000000000020000000000 := by rfl
theorem last_3 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_3 ok_3
set_option maxRecDepth 65536 in
private def pr_4 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xa0c145818b0326066c0d182a10b2a123424d84930922163412b825304820b140e582b70b2e06f40eb81b503ba06b415481e105aa0a8c12781e303ea07ec12e81a506f206740ca818d051a0a1413e827702ea05bc0b4816302be099c0ad815702a6098c12f858504560df42cc8207073608cc195833109ea13241a382e50a11166600480150006003c008839507e600f42c88147077a0f442ca848d093616342c2822b0a3a1664067846901e203bc2bd45858002002c00480150006003c003801307160e5c20f842108460f9420980250082090c122824d008607f40ef81d90b2205140a383bd0b260a0c145818b0326066c0d182a1035606cc0dd85850b2a123424d8493092212dc12b8253058a0ad40e582bd056e165c0de81d7036a0abc0ee81ad055209440f082d50546093c0f581f703f609740d28379033a06540c6828d050a161c2c5822f07060dd4107850906520c9428183bb09b11656000800b0006003c003801307160e5c210842307ca104c1218245049a010c0fe8591028e0ef42c982830516062c0c9819b03460a840d5858504b60b440eb81d1039616542cb825308b2162412b45978002002c001800f000e004c1c58397083e108c1f2841304860914126859305060a2c0c581930336068c15081ab036606ec15a82b7039206f416182af04ae115c12845958002002c00480150006003c003801307160e5c210842307ca104c1218245049a164c141828b0316064c0cd81a3054206ac0d981bb0932125c12b82530586072415a45858002002c00480150006003c0038013000a00441c2838707120e2c1ca8397083e1084211838d071e0e741f283f3079e104c00b8231046a08dc11f8243048a09340a6804303fe07f40ef81d90b2205140a383bd07a2164c141828b0316064c0cd81a3054206ac0d981bb08f6123c1ae8585037a06d415781ad05520944151824f0866115c0d2825304ae067414a82b5058a06540e482bd031a0b0c14681d705960a140ee81e105aa07d40fc825d0b2a090413e827702ea05bc0b4816302be099c0ad815702a6098c12f85970b1e095416e84bf046609641cd8445087a0d34288824901c2107407880cf0a39165e001800f000a00441ca83f3007a16440a383bd07a208ac1b385970b3608cc1cd851d0b32033c23480f101de15e22cdc00506560cc427b834109e51666001800f00220e541f9801703fe16440a383bd07a2147428d80cf01e2038a2cbc0370b220514112841d0a0e0da41244595802216440a383bd07a2163425e841d04b20d3412445938002002c001800f00220e141c3838907320e341c7839d079e005c0138231046a08dc11f814d029e09840a8815502b209940ae816102ce05b40b9827503fe16440a383bd07a205ec13d8277048205d41ec83e10b1a05bc28d8169017203cc0918163019a0454098815f04d20294083810b0232099c0ad815702a6098c12f859305ba08e41df83dd0a3e14dc1e383b10972084429a459380220fcc00b81ff0b2208cc1ed85110a1a106c1d78149027e08622c8c1430281163e000800b0006003c0088385070e0e241c5839707320e341c7839d07ca0f3c2098017004e08c411a8237047e090c122824d029a053c130815102aa0564132815d02c2059c0b6817304ea07fc1e8858f03560a840d1819b0326062c145828302f609ec13b824102ea0f641f0816f0a3605a405c80f30246058c0668115026209a4052810b023208e41df83dd0a3e14dc1e383b10972084429a458f800e004c008841f0842108c02181fd03be07640d982af037609442198457084a094c12b82b5058a072415e82c304aa075c16581dd0b1e0b5412e458f8002002c001800f00220e141c3838907160e5c1c6838f073a0f941e78413002e08c411a8237047e090c122824d029a053c130815102aa0564132815d02c2059c0b6817304ea07fc25f84bb04b2090413d827d050609dc1458175031605bc0c981690336058c0d1829b04d20a8411c82a9087e0f2c226824f0a460d3c08c824b0262100c09185188b0b002400a800700261084211804303fa077c0ec81c3039216140eb81dd05aa097424c849704ae094c16281cb056d1636001800f00220e541f9801703fe0f641f0851d0a36033c07880e28b1700040058003001e0e141c3838907160e341c7839d07ca0f3c00b8231046a08dc11f8243048a05340a7826102a205540ac826502ba05840b3816d02e609d40ff858704aa0d34256824104f609f41418277051609c40c5823d03260f341e282950a320924071842901e203642ad4589800e004c20f804303fa096c16881d7058607240e18589037a10cc15782508b13000400580150006003c0038013070a0e1c1c4838b072e10841c6838f073a0f941e78413002e08c411a8237047e090c122824d029a053c130815102aa0564132815d02c2059c0b6817304ea07fc1298577056a02d40dd80cd036602e40d582a10346066c0c9818b05160a0c13d824107b20f8428d4587800e004c20f84210846010c0fe81df03b2161c0de82af04a210cc22b825304ae0ad416281c9057a0b0c12a81d705960b4412c84b104b5161e0048015000e004c211804303fa077c0ec81c3039216140eb82cb05a2096412d84930962095c12a82c50579161600380130842108c0e882c30396095c15b845904a5) (q (ReplayFast.packedGroup 1 0xe1c1c4838b05ae0e5c2108423071a0e3c1ce83e5079e104c00f803d046208d411b823f04860914126814d008607f40ef81d90b22051c1de83d10b26) (ReplayFast.packedGroup 0 0x800b00120054001800f000e004c0028011070a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_4 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_4).2 = 0x20000000101002100000000002200008100000080020001010500000081000220 := by rfl
theorem last_4 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000101002100000000002200008100000080020001010500000081000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_4 ok_4
set_option maxRecDepth 65536 in
private def pr_5 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x58c134458b8002002c001800f070a0e1c1c4838b072e0e341c7839d07ca0f3c2098031006608c411a8237047e090c126814d029e09840a8815502b209940ae816102ce05b40b9827502f20a040bf8187031e065c2c281bd036a165405c80e3019a03c405580ad0162034c17a830506920884127858b037606cc153829f052e092c2018561043e15522c2c009002a001c00984210846010c0fe81df03b2161424c849704ae094c16281cb056d1656000800b0006003c1c5839707ca104c121824d035a0a8c0d28595033a0a1c0ca818d0309165e00a8003001e001c009800500220bcc18f841f0842108c1e78413008607f40ef81d90172038c06680f1016202d4069858b0b0a06f415782510866115c129857704ae0ad416281c9057a0b0c0eb82cb03ba09640f082d5096207d412e825506fa13ec1d384f48b0b002400a800700261084211804303fa077c0ec858503ae165c249849104ae094c16281cb056d162e000800b001200540038013000a004416c8421084610ac1ce83e5008607f40ef8593028a051c17183bd07a2126424b849b04ae15a41298425056a072416181d705960774168825903c2096c234847903d20d741b4852f078213522c8c0010016002400a8003001e001c009838b072e1084211842b073a0f942098243049a010c0fe81df03b2164c0a383bd0b22126424b84c70986095c12982c503960adc0de81b5035a0a8c0d2819d032a06340c282870b2a02e407180cd01e202ac05680b101b215a42c5841d08c610a42ad458b8002002c001800f072e0e3c1f2841300620934124829303460a6c15082a9049e0c1c12584030ac2087c2aa4595802e07fc2c98147077a165412083d907c2146a2cac0010016000c0078385070e0e241c582ef05e20e5c1c6838f073a0f941e78413002e08c411a8237047e090c126814d029e09840a8815502b209940ff8593028e0ef413f827902ee05c40b581650b2a0f2c11c826904d6058c133816902b605bc0ab817502a609dc131827d04be0a1411981830736062c28b81930806066c0d1829b0542092c1548307049d1656000800b0006003c1c2838707120e2c1778397071a0e3c1ce83e5079e104c00b8231046a08dc11f8243049a05340ff8593028e0ef428d85190736100c119825f04c6054c0ab815b04ce057c0b1816902de05d413b827d050a060c0c581930336068c14d82a104960aa4183824e8b2300040058003001e0e141c3838907160bbc178838d071e0e741f283cf002e08c411a8237047e090c0a6814f04c205440aa815904ca07fc2c98147077a164412085950b16066c0c9818b03060a1413e827702ea05bc0b4816302be09a4133823902b60f2c0ab851b02a60e6c131825f0465162e00480150006003c0038013072e10842118413002e093402181ff03fa077c0ec8593028e0ef40d182a1035606cc0dd858b0b2e124c248825704a60b1415a81cb03920adc16181bd059606d40d682a90546093c14d834b060e092c12c840308d214622c5c0070026004420f84210846164c0a383bd07a2162c2c481c70b0e075c2c281bd036a0abc1548251049e10cc22b834b060e094c2c782568b2b00040058003001e00441c2838707120e2c17782f1072e0e341c7839d07ca0f3c2098017046208d411b823f048609340a681ff0b26051c1de83d10172038c0798123019a03c408a81310162033c06c8113023216542be857f094a11a42cb81d70b0a06f40da858d035a0e6c1518233034a097c0ce8263032a054c0c68157030a056c143826704fe09e40bb817102d605941358239077e10fc29145978012005402181fd03ba0b4416a825b08f609722cac0010016002400a8003001e001c0098011070a0e1c1c4838b05de0e541cb8421084610ac1c6838f073a0f941f983cf082608c411a8237047e090c126814d008607f40ef81d90b26051c1de83d1091a124c24884b70a3a095c2b4825307360b1411981cb04be0adc13181bd02a606d40ab81ad02b60a8c13381a502be058c0b4816f02ea09dc13e82850306062c0c98295049210a42ad4591802e07fc2c98147077a0f641f085910a36033c07880e28b27050c0a0459180120054001800f00220e541f9804303fa0f441f0851d096616340de858503ae077416882d504b611ec12e458583a2072c2c2458f8006003c0038013072e107c2098017049a07fc0eb82c9058609640e48469056a06ec0d982ad03560944150847903460a64149824b0492100c20e84290a32156c07180f101b1163600a8003001e001c0098011072a0e5c20f83f3079e104c00b824d03fe146c05c80e3019a03c405a80cf0a3a1074124829303460a840d582af04a210cc22b85768b1700040058003001e00441c2838707120e2c1ca8397071a0e3c1ce83e507e60f3c2098017046208d411b823f048609340a6814f04c205440aa815904ca05740b0816702da05cc13a8179050205fc0c3818f032e067c14e81ff03520a9414f824f03420a5c183830503320a4412581910492100c0c4841d03020a0c13d824107b2145c28e80e301e2033a2c3c0070026108c0e782c10392161c12b4589838206ec0038013083e10840d882ad03720944159843304a5161e0038013083e108422b845904a2094c15682b50375161600380130842108c0e182b70392094c161845904ad) (ReplayFast.packedGroup 3 0x5c0138231046a08dc11f814d029e09840a8815502b209940ae816102ce05b40b9827503fe164c0a38585037a06d42ca80b90246033409880a50232162c0bd827b0b1209dc120821102ea0f840b7816902c609a411c83bf07ba147c1d883c70a6916462c881988b1700040058009002a0e2c1f282430932131c26184c10b1616241418181031206442c881988b1300040058003001e00441c2838707120bc41c6838f073a0f3c1188235046e08fc0a6814f04c205440aa815904ca05740b0816702da05cc13a8593028e0f442c281bd036a16540798115021605ec13d8277048205d41ec83e10a6e05bc1ee81690472)) (q (ReplayFast.packedGroup 1 0x16542c98283030206240c881990b2206841828349053e093c15381b30b2e06ea2c9c0010016000c0078011070a0e1c1c482f107320e341c7839d079e) (ReplayFast.packedGroup 0 0x2002c001800f07160e5c1f28413048609342c281bd036a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_5 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_5).2 = 0x20000000101002000000000002200008100000080020002010500000081000220 := by rfl
theorem last_5 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000101002000000000002200008100000080020002010500000081000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_5 ok_5
set_option maxRecDepth 65536 in
private def pr_6 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x33c0698107021614742978417077e0ed40a48537043204f409f83d507a6142c201858d032206240c0828302f609dc0ba816f02d2058c0af826904ce08e40ad82dd02ae143c0a9823304c6097a2c6c003001e0e5c209824d033206842c6829e8b1f00040058009002a000c0078007002600441c58395072e107c1f283ed07e60f3c209823f048609342c281bd0b22051c1de83d10b1e0f641f0851b0172038c0798123019a03c408a81310142028c05680af016202d406780d3020e042c0898119023a1474259841d0b26122c24c8457090e16041288599055e058c0d58169054205bc0d1817504ee05ec1418181031206440cc829303420a64124829f054e093c184824b080610142ae45938002002c00480150006003c003801307160e5c1cc841f08560e741f283ed079e104c11f8243049a16140de859304a215a415784970356160415081a3033616640b1816902de05d413b817b050606040c48191051e066414981a10532092414f82a7049e0c241258403080a14ec29f83ff0956091c2af830d0acd1666000800b00220e141c38389071a0e3c1ce83ed07e608c411a8237029a053c130815102aa0564132815f04d2099c0ad815702a6098c12f859907ce0fac2cd854108e208e416e850f0465166e00883ed0b22051c21783fb04660b7411c83bf0a4116661f6853b0a7e0fec238823305ba08e22c9c00b002a000c0078007002600441f683cf082600942c88147077a0f4421984250aee131c260853707be04fc10c8149083614ec2a083e907d6119c2978593041e14ca2c7c0010016002400a8003001e001c0098385070e0e241c5839708560e341c7839d07ca0f3c2098041046208d411b823f048609340a6814f04c205440aa815904ca05740b0816702da05cc13a8585037a06d40d682a3034a06740ca818d030a0a1c2c88147048209ec13f828304f206040c481910332068414f858f017203cc09a858b019a045409d8499092e126c26380b1022604e42b48579045e11a423c84750ae9163e000800b00120054001800f000e004c1c58397083e108421183e5079e104c11f8243049a010c0fe81df03b216140de81b5035a0a8c0d28591028a051c1de858f08d211841e683cb0b0e095c162859702c605a40b7817504e609dc11e827d050a060c0c5819303360a540d182a103560aa40d982af049e06ec128843304a60ad40e482bd058609540eb82cb03ba0b4412c81e106b20d341aa81f70492140c20e836b0ab6096c06c849b01e203bc2bd45978002002c0088385070e0e241c6838f073a0fb41f98231046a08dc0a6814f04c205440aa815904ca16440a383bd02be09a4133823902b60b740ab815304c6097c119839b07f6145c1f483910a76143c07d8115020d161e000800b00120054001800f000e004c0088385070e0e241c58397083e0e341c7839d07ca0fb41f983cf082608c411a8237047e090c126814d029e09840a8815502b209942c281bd0b22051c1de84930932115c2be8251025e0abc09881ab022e0a840d1819b0326062c0c1828504fa09dc0ba816f02d2058c0af826904ce08e40ad82dd02ae054c131825f04660e6c1fd850f0722145a2c7c00b00120054001800f000e004c1cb841f07da104c1268585037a16440a383bd0a36146420a83c508060fa42c785870926115c243857d04a203bc15780f103560a9c06c82a1049e068c14c829304960c242ac82488b0f00040058009002a000c007800700260e5c20f838f07ca104c018824d0b0a06f42c88147077a161c24884330afa094406580ef055e033407881ab054e02ac06c82a1049e068c14c829304960c241248559043e155a2c3c0010016001c009801108560e741f283ed0b22051c1de83d10b2a14fc2c3857b019603bc06680f1014202c406985930ad21094233852e8b2b000400580150006003c0038013002210ac1ce83e5079e104c2c88147077a0f4406080e9019a03c405080b1016a034c2c985690aee109425b852e8b1f00040058009002a001c009801108560e741f28591028e0ef41e88499092e126c2c780cd014202c42b484250b26165407480fb01e2045406981130a5e11e42bc4595802600441f68591028e0ef41e8853f0b0e119c2bc852f01de03c406945938002002c001800f071e0e741e78591028a051c1e0852c8b23050c0a0458f8182032c2c385788b1b000c007800700260e5c20f8413049a16140de8401084e094415781ab054e0a8412781a305320a4c12583090491161e000800b0006003c0038013072e107c215839d07ca0fb4209824d0b0a06f429f84a908ea09442b482af016206ac15380cd0542093c06181a305320a4c12583090ab609222c2c009002a001c00984210846010c0fe81df03b2070c0e4858508f6161c0eb81dd05aa097424c849704ae094c16281cb056d161e00380130842108c0e882c30396095c15b845904a516162c281cb0b0d162e000800b0012005400380130022107c215839d07ca02e407180f3019a03c408a80b101ba044c2bd857d0926124425b84b50ad2109c21284750ad5162600883ed07b20f84221851b0a6e03cc08a810a8b0f002400a800700261084211804303fa070c15b81c904a6124422c825b04ae0b440eb82c28b0b002400a80070026108c02181fd03be07640e882c503ae095c168849304b5) (q (ReplayFast.packedGroup 5 0xe2c1c6838f073a0f941f683f3079e08c411a8237047e090c0a6814f04c205440aa815904ca05740b0816702da05cc13a8591028e0ef42c7844704f609f41418277030205d40c4816f032205a42c68163080610140af82690a32099c079812302b604540988157020e04740a9854304c6112c12f823905ba08cc1cd843d0a21161e000800b0006003c0088385070e0e241c5838d071e0e741f283ed07e60f3c1188235046e08fc121814d029e09840a8815502b209940ae816102ce05b40b982750b22051c1de858f088e0f841e5824104f609f41418277030205d40c4816f032205a42c681630806057c13482670472056c16e815702a6098c12f8233073610f428b851101e60454083458f8002002c00480150006003c0038013070a0e1c1c4838b072e107c215838d071e0e741f283ed079e104c1188235046e08fc121824d029a053c130815102aa0564132815d02c2059c0b6817304ea16140de8591028e0ef42c7842707fa094415781ab0542068c0cd81930316060c142858707c20f2c120827b04fa0a0c13b818102ea06240b7819102d216340b1840302be09a4133823902b60b740ab815304c6097c119839b0a2e02e42c580cd0932125c05885688b0f000400580150006003c003801300220e141c3838907160e54215838d071e0e741f283ed07e60f3c01f8041046208d411b823f048605340a7826102a205540ac826502ba05840b3816d02e609d42c88145028e0ef41e88587080a10b41f4858d0a32064405c80e301e604d40c480cd01e2045409d81810166033c068810b022604e4141827b04820f6428e84b3082e10dc0a48219027a04fc1ef853709720f8c1eb85810a4e08bc22e8575045a122c2b945878002002c00480150006003c003801300220e54215839d07ca0fb41f98591028a051c1de83d10b0e16641ec851b0172038c0798123019a03c408a81310162033c0688113023a15a428e85430902124424b847d082e16040a484a90432164c09f83c307be149a2ccc0010016002400a8003001e001c0098385070e0e241c5842b071a0e3c1ce83e507da0f3c1188235046e08fc121814d029e09840a8815502b209940ae816102ce05b40b982750b22051c1de824104f60a0c0c081890322163420185190172162c0668497016215a22c3c009002a004c0088591028e0ef41e884890926126424285930482162c2be858701de0efc07880d30a5d164e000800b0006003c0028011070a0e1c1c4838b072a0e341c7839d07ca0fb41f983cf046208d411b823f048605340a7826102a205540ac82650b22051c1de83d107b2146c05c80e301e6033407881150136) (ReplayFast.packedGroup 4 0x86c2a8458b8012005400980410b1e12242458493093215fc11784a50ae9164e000800b002a000c0078007002600441cb841f071a0f941f683f3082600ac1268585037a16440a383bd0b1e111c228858707ee10141f485190172038c09180cd01e204c405380d7023a15042278251055e06ac15081a30b1a10742a7847f042a15122c4c0010016000c0078007002600441c2838707120e2c1ca8397083e0e341c7839d07ca0fb41f983cf082608c411a8237047e090c126814d029e09840a8815502b209942c281bd0b22051c1de83d10b1e111c2c383d90886146c07180f3024603c408a8131019e041c08e851d0a76150420e840507ce113c2258251055e06ac15081a30b1a06440c48181050605ec13b817502de05a40b1815f04d2099c11c815b05ba055c28981530466098c12f458d8006003c1cb8413049a066414981a10532092414f824b054e0c2412745878002002c001800f000e004c008838b072a0e5c20f83e507da0fcc209803d048609342c281bd0b2205140a383bd07a2163c115844708a2109c12882af03560a840d1819b0326062c0c182850b0e163412083d90b12110c28d80e301e603c408a80cf01a2043c28e84170292086409e813f08760f5c2b78527085a0f0c22e85928b1b00040058003001e00441c283870712))) (q (q (ReplayFast.packedGroup 3 0xf941e78413047e090c1268585037a16440a281470b1e11442c3858907c20f2423083cb048203a408e80f102620374091859702c605a40b7817504ee09f414281830316064c0cd81a3054206ac1578251089e15aa2c4c00100160054001800f002600441c2838707120e2c1c6838f073a0f941f683f3079e104c015802d046208d411b823f048605340a7826102a205540ac826502ba05840b3816d02e609d42c88147077a163c22384510b0e1624120827b050606040c481910b2614ec06080e901f6047406680f1022a04c405380a901ae044c091812d0a3614642c58415078a0e442a7847f042a16542a284c50986) (ReplayFast.packedGroup 2 0x5540ac826502ba05840b3816d02e609d42c281bd0b2205140a383bd0b1e111c22885870b120f84230824104f60a0c0c081890322165c29d854107ee10142278251055e06ac15081a30b1a088420e855b018603f40668115014e04342a7847f042a15122cbc0010016000c0078007002600441c58397083e)) (q (ReplayFast.packedGroup 1 0x54001800f000e004c0088385070e0e241c58397083e0e341c7839d07ca0fb41f983cf082600ac0198231046a08dc11f8243049a05340a7826102a2) (ReplayFast.packedGroup 0 0x10016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_6 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_6).2 = 0x20000000101002200000000002200008100000080020001010500000081000260 := by rfl
theorem last_6 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20000000101002200000000002200008100000080020001010500000081000260 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_6 ok_6
set_option maxRecDepth 65536 in
private def pr_7 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x290425)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_7).2 = 0x200000000000000000000000000000002000000000000000000 := by rfl
theorem last_7 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x200000000000000000000000000000002000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_7 ok_7
set_option maxRecDepth 65536 in
private def pr_8 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 4 0x162a2c7c0010016002400a8003001e001c0098385070e0e241c58397083e0e341c7839d07ca0f3c2098231046608d411b823f0486093412e814d04be098c0a9815702b6099c0af816302d205bc0ba827702f60a0c0c08189032206640d0829f00860b540ee8585037a16240ea82c9059e124c22b825b04a20abc0d582a70542093c0d1829905261634208846d049609641ad858a8b1b000416c82ed04ba161c0a2858903aa076c16981ef04920d8c1b484e48b17097402182d503ba161c0a2858903aa0b240ed82d303ee09641b585008b1300040058003001e001c0098385070e0e241c58397083e1084211838d071e0e741f283cf082608c41198235046e08fc121824d029a097c131815302ae056c133815f02c605a40b7817504ee05ec1418181031206440cc81a1053e06a40d881b9039e07242c4825305660ad40e381bb05820ab412b845704a11626000800b0006003c0038013070a0e1c1c4838b072e107c211838d071e0e741f283cf082608c41198235046e08fc121824d029a097c131815302ae056c133815f02c605a40b7817504ee05ec1418181031206440cc81a1053e06a422c843304ae094416082ad038e07040dd4587828605022c2c00700261084211825d00860b540ee81d703a2072c0e182b70392094c161845904ad) (ReplayFast.packedGroup 3 0x7dc2c78257058616140d5858d0542096c0d1848d0922066c12981930566062c15d8183050a05f413e8279048209cc1ec83e1095e12b428e825904aa033c1aa80f109fe038c1ac8515078a08f22c2c0070026107c210842304ba010c16a81dd03ae16140de858f04ae0b0c0e481b3055e06ec12882b50866094a2c6c0010016000c0078385070e0e241c58397071a0e3c1ce83e5079e104c1188233046a08dc11f8243049a09740a6825f04c6054c0ab815b04ce057c0b1816902de05d413b817b050606040c481910332068414f804305aa07742c482c903560a9c150824f03460a64149858d082211b4125825906b6)) (q (ReplayFast.packedGroup 2 0x441c2838707120e2c1ca83970842108c1c6838f073a0f941f983cf0826005c1188233046a08dc11f8243049a09740a6825f04c6054c0ab815b04ce057c0b1816902de05d413b817b050606040c481910332068414f81a9036206e402181ff05aa07740eb8587028e0ef41e8858903aa0b240ed82cf05a6) (ReplayFast.packedGroup 0 0x40058009002a000c00780070026)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_8 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_8).2 = 0x24000000102002000000000002201008140000080010000010500000081010220 := by rfl
theorem last_8 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x24000000102002000000000002201008140000080010000010500000081010220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_8 ok_8
set_option maxRecDepth 65536 in
private def pr_9 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 4 0x16240a383d1090211f429345918016000c007801107320f3c00b81ff0b12051c1de83d1073e0ec41e38515047608f405c80f305d6033408a80a5021614d429b458f80160b7400b81ff0b12051c1de80e301ca14541cf851e8b1700040058003001e001c0098011070a0e1c1c4838b05ba0e642108423071a0e3c1ce83e5079e005c1188235046e08fc121814d029e09840a8815502b209940ae816102ce05b40b9827503fe16240a383bd07a210cc22b842504a6095c2c5828302f609ec13b824102ea09c41ec83e102de05a4136816304d208e41ee858d0a3e0e7c1d883c70a2a08ec11e80b901e60bac0668115014a042c29a85368b1b0054001800f00220e541f983cf082616240a383bd07a202f407280cd01e202d40678577091a14722c5c003001e0bbc1cb8413049a097402182d503ba161c0d582a10346066c0c9818b0b1205140c0828b031209140c8840f08d606640d08299053e092c0d481b103720acc0e382c103aa0b240ed825905a60d6c1ab81f70a0116260a181408b0f001c009841f0842108c12e804305aa07740eb8587037a06cc15781bb04a210cc22b825304ae0ad416181c88b0f001c00984210846097402182d503ba075c0e881cb03860adc0e482530586116412b458585de06041458189048a064420682930491) (ReplayFast.packedGroup 3 0xf3c1188235046e08fc121814d029e09840a8815502b209940ae816102ce05b40b982750b12051c2c582510b260a0c0bd827b04ee09040ba83d907c205bc2c781690472058c13445938006003c003801305de0e5c2108423082609342c381ab0542068c0cd8193031606041458189048a0644207846b0332068414c829f049606a415681bb0382071c2c981cf0582072412b82b508b2094a2c9c25d00860b540ee8589028a075416481db04b20b4c1ad835703ee14022c7c001001600540038013002210ac1ce83e50b12051c1de83d1077e0f742c780f101a2034c06d85930ad21224242852e8b270054009801107e6)) (q (ReplayFast.packedGroup 2 0x53c130815102aa0564132815d02c2059c0b6817304ea07fc2c381ab0542068c0cd8193031616240a3858b0b0a0a0c0bd827b04ee09040ba827107b20f840b7816904da058c1348239077e0f742c785910866115c2c6851e8b1700040058003001e001c0098385070e0e241c582dd083e0e341c7839d07ca) (ReplayFast.packedGroup 1 0x800b0006003c003801300220e141c3838907160b741cb838d071e0e741f283cf0826005c1188235046e08fc121824d029a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_9 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_9).2 = 0x4000000002002000000000002200008140000080010000010500000081020220 := by rfl
theorem last_9 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000000002002000000000002200008140000080010000010500000081020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_9 ok_9
set_option maxRecDepth 65536 in
private def pr_10 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 6 0x6ac15381bb0542093c15a81a30532072414981cf03220754164818903b60a2416981f303f2141c1b5825908de11ac125824506220c04278458d8002002c001800f000e004c0088385070e0e241c58397083e108c1c6838f073a0f941c983a9079e104c1cd801d004e00c41188235046e08fc121824d029a053c130815102aa0564132815d02c2059c0b6817304ea16140de8589028e0ef41e8813d027e0ebc1dc850d016e041c08b80cd022a04c405a80f30256163412882af03560a9c150824f03460a64149819103120604141817b04f609dc120827107c214dc28a821107c6100c102823d04960c5c188834309ae01a404b80710132018c04984e9043e137a2c7c0010016000c0078007002600141c2838707120e2c16c82ed072e107c2108423071a0e3c1ce83e5079e104c1188235046e08fc121824d04ba05340a7826102a205540ac826502ba05840b3816d02e609d40bc828102fe061c0c78197033e0a740d38589028a051c171836909ca015c0328079012207bc02f8071010a0264169804700de020404a81db0a0e13540ea836506ce0f0426981cf0392163c12b845708b2094412982ab056a06e40dd82b3055a071c15d81a9039a095414f82c7034206640c8818903020a0c13d8241094609641ac85008b17000c0078007002600441ca8397083e0e4c1d48413073600dc1268585037a16240a383bd07a2089428e80bb019e033407880b501c2039c2c68251055e06ac15081a30b1609241af8149043204fc1d783b90a19162e000800b0006003c0088385070e0e241c58397071a0e3c1ce83e507260ea41e78413073608c411a8237047e090c126814d029e09840a8815502b209940ae816102ce05b40b9827502f20a040bf8187031e16240a383d105220a4c0d08191053e06241538181049e0a0c1b0827b0292090410c83db07c214dc09e813f07a614322c3c003001e00441ca839307520e6c2c48147077a0f44236841d0a3a033c07880e101de15fc2c083db088a14422c8c0010016000c0078007002600441c2838707120e2c1ca8397083e0e341c7839d07ca0ea41e78413073600dc1188235046e08fc121824d029a053c130815102aa0564132815d02c2059c0b6817304ea05e4140817f030e063c2c281bd0b12051c1de83d10b220d84112835f049e147412480bb052203340d080b5053e163415382af04a11646000800b0006003c0038013070a0e1c1c4838b072e107c1c6838f073a0f941e78413046208d411b823f0486093412e814d029e09840a8815502b209940ae816102ce05b40b9827502f20a040bf8187031e010c16a81dd0b0a06f42c48145028e16441b5836908b6092414881a1053e06a40d881b90b0e094415782ad03560a9c0dd82a1049e07040d18299038e0a4c160819103aa0b240c481db04b20a24169846f08d607cc125824506220c0427845878006003c003801300220e5420f842107520e6c12e804305aa07742c48147077a0f4421c8433084a163412980b5056603340e380bb018e0b0428e82c9082e0964250856a8b2300040058003001e001c0098385070e0e241c582d905da0e5c20f8421071a0e3c1ce83e5079e104c1188235046e08fc121824d04ba05340a7826102a205540ac826502ba05840b3816d02e609d40bc828102fe061c0c78507010207e404282d300f2076c27281d504920b0414881c70342070414f81bb035206c415681b904a20acc21982528b1f000400580150006003c003801300220e141c3838907160e541cb841f08420e341c7839d07ca0e4c1d483cf08260e6c00e8027006e08c411a8237047e090c126825d029a053c130815102aa0564132815d02c2059c0b6817304ea05e4140817f030e063c0cb819f053a069c02182d503ba16140de8589028a051c1de83d10292086409e813f075e0ee428680b701c2041c06680f1022a027c05a80cf01a2035406b80f30a3a089420e858d04a20aac15781b903560a842c782530902120c23e8527079214541e28403040a0e7c29582110b220a7c0d482a7055a093c0dd81c1038e0b040ea82c903b60b4c0f781f70b0e0a4414c858b049611ac12c836b06b614022c3c00105b20bb42c481450492161c27245918002002c001800f070a0e1c1c4838b05b20bb41c6838f073a0f941e78231046a08dc11f8243029a053c130815102aa0564132815d02c2059c0b6817304ea05e4140817f030e063c0cb8589028a068414b81990522092c0c8824903120da40c084e50506015c0bd805f04ee0124138823d06860c5c26b458f8002002c001800f070a0e1c1c4838b05b20bb41cb838d071e0e741f283cf082608c411a8237047e090c126825d029a053c130815102aa0564132815d02c2059c0b6817304ea05e4140817f030e063c02182d503ba16240a282b3056a071c0dd82c1055a075416481a903b60a7c16981a103de0a442c384e50491163600a8003001e001c00983cf082610cc22b85768b17000400580150006003c003801300220bb41cb842107ca0ea4209802f001a093412e8585037a0abc15681ab03760a840e082b50532071c129824b05821204219847f0622075429c81db0a8e0b4c10e81f309e116260a181408b0f0dac1b4825908da09222c2c00700261084211825d00860b540ee81d703a2072c0e182b70392094c161845904ad) (ReplayFast.packedGroup 4 0x1644271821f0b1d1646001800f00220e541c983a9073600dc2c48147077a0f44112830b0a3a0524067821901e204fc07083af0a191636000800b002a000c0078007002600441c2838707120e2c1ca8397083e10841c6838f073a0f941c983a9079e104c1cd8037046208d411b823f048609340a6814f04c205440aa815904ca05740b0816702da05cc13a8179050205fc0c3818f032e067c14e81a70b12051c1de83d108ae1164243825104a60aac15681b903520a94159829f049e071c15d81a1039a066414882c7032209240c4818105120a0c13d824107b6163c112830b0a3a0524067821901e204fc07083af0a19163e000800b0012000c007800700260e1c1c582d905da0e5c21084230b1205142c28505009a01fc02f808500ae016403b84e509c60d5c2708259062211ac25184f1048a0ccc12a458b800e004c210842303820ad40e382530582116412b45858002002c00480150006003c0038013000a0e141c3838907160e5c20f842108460e341c7839d07ca0f3c2098231046a08dc11f8243049a09740a6814f04c205440aa815904ca05740b0816702da05cc13a8179050205fc0c3818f00860b540ee8585037a16240a2848f06ba161c2c5858f04920a440d0829f0352163410c814906ca164412b845708b2094412982af055a)) (q (ReplayFast.packedGroup 3 0x143c1ed843d072215ec24f85148b0f000c0078011072a0e4c1d4839b0b12051c1de83d10b0a123428e80cf01e203841d783b90a191616000800b0012000c0078007002600441c2838707120e2c16c82ed072e107c2108423071a0e3c1ce83e5079e104c0188231046a08dc11f8243049a09740a6814f04c205440aa815904ca05740b0816702da05cc13a8179050205fc0c3818f032e067c14e81a700860b542c28505009a017c02b858704b60b3c0ea81cf0392162c0dd858d04ae160c160843304a20aac15681b903520a940df829f049e071415c81a1057e066414882c7032209240c4818105120a0c13d824107b6) (q (ReplayFast.packedGroup 2 0xe4c1d4839b0b12051c1de83d10b0a12342498491096e12d428e80bb019e042406680f1022a02c407080e301de04042b484250b0e04fc10c81490b1611141fc856b094215ec1ed83e10a1a0e4428a458b8016000c0078011072a0e4c1d4839b0b12051c1de83d10b0a123428e80cf01e2038407180ef0a22) (ReplayFast.packedGroup 0 0x10016002400a8003001e001c0098011072a107c215839d07ca))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_10 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_10).2 = 0x24000000102002000000000002202008140000080010000010500000081010220 := by rfl
theorem last_10 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x24000000102002000000000002202008140000080010000010500000081010220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_10 ok_10
set_option maxRecDepth 65536 in
private def pr_11 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1b0405)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_11 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_11).2 = 0x2000000000000000000000000000000020000 := by rfl
theorem last_11 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_11 ok_11
set_option maxRecDepth 65536 in
private def pr_12 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xe2c1cb838d071e0e741f283f3079e104c00b801d004e08c411a8237047e090c126814d029e09840a8815502b209940ae816102ce05b40b9827502f20a040bf8187031e065c0cf829d03fe162c0a383bd07a206a4152829f049e068414b8379033206440c4818105120a0c0bd827b04ee09040ba827102de05a40b1815f04d2099c11c815b05e20b740ab824502a6103c131824b04be0e0411983fb0a22041c08b8115026203cc09585150a6e0f141028211047a0c5426b8075012e021404c80830126142419384e68b1b00040058003001e0e141c3838907160e341c7839d07ca0f3c1188235046e08fc121814d029e09840a8815502b209942c5814503aa0b24167825903c20e0c0fb84ff0a020d441ab8239049209a41498163032205a40c4816f030205d4141817b04ed164e000800b0006003c003838b072e0f941e78413002e007411f8243049a07fc2c58147077a02dc05c8515078a100c10283910b12058c0b4816f02ea09cc13b823d02f60dd41bf8283030206240c8819903420a6414f824b03520ddc15681bb056a07240e781d5059e07840f581fb09ae0c9428445898002002c0088385070e0e241c6838f073a0fcc00b8231046a08dc0a6814f04c205440aa815904ca07fc0af826904ce08e40ad82dd02ae14340a9823304c6097a2c7c00100160054001800f000e004c0088395084610ac1ce83e507e60f3c209858b028e0ef41e882570b1e16241e2840308120fa42c9858d084a15a405880ff019a045405d81110a3a12cc2bb458d8002002c00a8003001e00441ca838f073a0fcc1e784130b1605140a383bd07a2163406680bb017e147429784b3078215dc2968111022a03da2c6c00100160054001800f00220e541c7839d07e60f3c209858b028a051c1de83d1014202d42bb848d0a3a042408a80f90a5e0f0429645938002002c00a8003001e001c0098011072a10ac1ce83e507e60f3c2098017005207fc2c58147077a0f4425384b70aee02d408880cd022a02ec06080c5019603fc28e85810ad2107423384650aca084c223853c8b1f000400580150006003c003801300220e141c3838907160e5c20f838d071e0e741f283cf0826007c1188235046e08fc121824d029a053c130815102aa0564132815d02c2059c0b6817304ea162c0a3840b040e0e6c1ec824104f60a0c0c08189032206640d0829f0352163c0cd82930326062c0c1828b050a09f413b817502de05a40b1815f04d2099c0ad815702a6098c12f823305ba0bbc11c8245077e103423582490b260b0c0e482b503760ab412884390b1a12dc2bf85770196033405a458d8b1a031c06e80cd01e2028407285908b27010c0fe81df0b1605140eb82cb03ba09640f0838306ae07dc280458f8006003c1cb8413049a010c0fe81df03460a840d581b303760ad40e482c303ae0b2c0ee81e103e607ec2c745918002002c001800f00220e141c3838907160e341c7839d07ca0f3c00b8231046a08dc11f8243029a053c130815102aa056413281ff0b1605140a383bd07a2060c145858d050a048413e813104ee04a40ba852f02de0f040b4852d02c6057c134826702b6055c0a9826304be08cc16e82ef047209141e384310a41163e001800f072e104c1268587037a06d40d682a30b16068c14d82a10552093c1bc84ef09da0fbc0a48219027a0dcc1bd850907060e0412c846f04951636000800b0006003c0038013070a0e1c1c4838b083e0e341c7839d07ca0f3c1188235046e08fc121814d029e09840a8815502b209940c1828b050a09f413b817502de05a40b1815f04d2099c0ad815702a6098c12f823305ba0bbc11c8245084e10c42b54589802a000c0078011072a0fcc1e78413002e07fc2c58147077a0f442c485150172038c06680f1016a033c2bb848d0a391626000800b002a000c0078385070e0e241c5838d071e0e741f283cf082608c411a8237047e090c0a6814f04c205440aa815904ca05740b0816702da05cc13a858b028a051c24f83e1079211841e5824104f60a0c2c484b30afe15dc06580cd01691626000800b0006003c003801300220e141c3838907160e541cb841f08560e341c7839d07ca0fcc1e78413046208d411b823f048609340a6814f04c205440aa815904ca162c0a383bd07a2147405d80cf021203340788115016203bc08085690af6114c2c482c303920ad40dd81b303560a840d1819b0326062c0c1828b050a09f413b817502de05a40b1826904720bc41228427089e15aa2c4c04303fa077c2c58147077a075c16581dd0b1207dc0f0458b828605022c4c0010016000c0078007002600441c2838707120e2c1ca8397083e10ac1c6838f073a0f941f983cf0826005c01d8231046a08dc11f8243049a05340a7826102a205540ac826503fe161c0de81b5035a0a8c0d2819d032a06341e8851d0176033c08480cd01e2045405880e3020215a428a8425093e0f841e5825904820e0c27f822906a60d442b58239084e09a41228163051a05a4142816f04fa09dc0ba45878012005400380130842108c23d804303fa077c0ec81c30392161c0eb82d104b6124c248825704a60b140e582b68b0f001c00984210846074416181cb04ae0adc22c82528b0b0054001800f00220e541f9801703fe034408d80f10262038c07781250a2a14741f084b30afd) (q (ReplayFast.packedGroup 6 0x163c24885930b0a11bc23584a10b0e0efc1058591087e0f742be8113022a03cc07a8515073e14822c8c015002600441f9801703fe162c0a383d10b1e120423e85270a46034407880e48b0f00040058009002a000c007800700260e141c3838907160bb41cb841f084611ec1c6838f073a0f941e78413046208d411b823f048609340a6814f04c205440aa815904ca010c0fe8587037a163c24884590866096c12b825105a20abc0eb81ab05860a840d1819b0326062c0c182850b220a0c0c0828b031209140c882f1033208e40d0829904d20a7c125816303520a9c18c8169055a093c0b781bb02ea070413b81c7057609f4160824103aa128c167825503c20ccc19d81ed09b51646000800b00120054001800f000e004c0028011070a0e1c1c4838b072e107c211847b071a0e3c1ce83e5079e104c1188235046e08fc121824d029a053c130815102aa0564132815d02c2059c0b6817304ea05e4140804303fa161c0de858b028a0b8c2c7849108b210cc12d825704a20b4415781d703560b0c150859302f609ec13b824102ea128c0b7816902c6057c13482670472056c17882dd02ae09140a9828904c6062412f8191046606641ed82990b22092c1568377070206ec0e081c705760b0412a81d506fa0ce419682cf03c207940f881fb099a142418e82e709cd1616000800b00120054001800f000e004c0088385070e0e241c5841f084611ec1c6838f073a0f941e78231046a08dc11f8243029a053c130815102aa0564132815d02c2059c0b6817304ea010c0fe858f09221164219825b04ae094416885930b320a0c0bd827b04ee09040ba816f02d2058c0af826904ce056c0ab815304c6097c2c2823905ba08cc1ed8591055a06ec0e081c70582075416482cf04b207841c1835103ee13fa2c2c00b002a004c00883f3002e008c0ff858b028e0ef41e8858f090211f42c983bf04160f7429380d10b0a03c41cf80e50a3d166600480150006003c0038013072e107c211847b0826093402181fd0b0e06f42c581450b1e124422c843304b6095c12882d1055e06ac15081a30336064c0c58181051606240c881990526068414f81a9055a06ec0e081c70582075416482cf04b207841c181f70a0213fc1ab83530492103412245938002002c00480150006003c0038013070a0e1c1c4838b072e107c211847b071a0e3c1ce83e5079e104c1188235046e08fc121824d029a053c130815102aa0564132815d02c2059c0b6817304ea010c0fe8587037a162c0a2858f09221164219825b04ae094416882af03560a840d1819b0326062c0c1828507360f64120827b04fa0a0c13b8181051605d40c4816f032205a40cc829302c6068414c815f053e099c0d4815b055a055c0dd81530382098c0e3825f058208cc0ea82c905de0b3c12281e1081e103423581f70496092412c838106ae14022c7c0010016002400a8003001e001c0098011070a0e1c1c4838b072e107c210847b071a0e3c1ce83e5079e104c1188235046e08fc121824d029a053c130815102aa0564132815d02c2059c0b6817304ea010c0fe8587037a162c0a383bd07a2094c2c784890916124c22b848504b6094416882af03ae06ac0e882a10346066c0c9818b03060a140be82790b26102c1cd83d9048209ec13e828304ee0a2c0ba816f02d2058c0af826904ce056c0ab815304c6097c11982dd05de08e412283bf08d614bc2bf80d301e203ba2c9c0010016000c007801107160e541f283f3002e007412181ff0b16051c1de83d10b261474067810901e2045407080e301de03e42cc852f0a2a0efc20182050722165c2c4840d0b2a0a0a2ccc58b028e127c1f0857e8b2700040058003001e0e141c3838907160e5c1c6838f073a0f941e78413006e08c411a8237047e090c126814d029e09840a8815502b209940ae816102ce05b40b982750b16051c112841d0b26166424f83e10796163412081cf04f6072414182b5030206ec0c482ad032206a40cc829f034116660058011002e007401181ff0b16051c1de83d10a5e034c07880e101c603940778515080608141cf83910b2e082c28f8521087e0f7425085788b2f0004005801107160f94121858905061654235858d0b0215fc0e784430392164415a81bb05591626000800b0006003c0088385070e0e241c6838f073a0f3c1188235046e08fc0a6814f04c205440aa815904ca05740b0816702da05cc13a817b04f609dc120817502de05a40b1815f04d21624133823907b6056c16e823302ae097c0a982628b2b000c0078397082609340c0828b031209140c8819903420a6414f824b03520ddc1c08319055a139c0dd81f1056a07840e482cf03aa073a2c9c0010016000c007800500220e2c1cb83e50826090c126858b028a051c1df83b50792164c06680a30b220ab40dd82b503920af40e781d50b1a0b3c237846b03c207940f881f30b2a0a0c0c0828b031209140c8819903420a6414f824b054e0ddc1c08319049e139c16d84ee8b2b00040058003001e00141c2838707120e341c7839d079e00841188235046e08fc0a6814f04c205440aa815904ca05740b0816702da05cc13a858b028a0b8c0bd827b04ee09040ba8271094605bc12a816902c609a411c8339065a133418a8209047a0f1429845918002002c001800f000e00441c283870712) (ReplayFast.packedGroup 2 0x800b0006003c1c2838707120e2c1c6838f073a0f941e78231046a08dc11f8243029a053c130815102aa0564132815d02c2059c0b6817304ea162c0a3858f093e0f842cc8241050609ea2c7c00b001200540088017004607fc2c58147077a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_12 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_12).2 = 0x24000000102002000000000002200008180000080010000010500000081000220 := by rfl
theorem last_12 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x24000000102002000000000002200008180000080010000010500000081000220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_12 ok_12
set_option maxRecDepth 65536 in
private def pr_13 : ReplayFast.Prog := (q (q (ReplayFast.packedGroup 5 0xa7c0d481b103720acc0e382c103aa010c0fe8589028a0b3c16881e103ae0b240fb82c30392161c15a81bb036606ac15081a30532066c14981930316060c142827d048212f412c858f06aa0d5c27f824906b61044125458d8002002c00480150006003c0038013000a0e141c3838907160bb41cb842108460e341c7839d07ca0f3c209849b0932125c1188233046a08dc11f8243049a094c12b814d04be098c0a9815702b6099c0af816302d205bc0ba827702f60a0c0c08189032206640d0829f035206c40dc82b3038e0b042c4814506ba163416181c90b0e0ad41b381bb0b0a06cc12781ab0542068c14c819b0526064c0c5818305160a1413e8241097a162c16481dd03c207b40fc850706d20924208840d0496091418c833b0666136a2c5c009002a126c2c585070b1e019c038806e8b1b00040048015000a0b64176849b008607f40ef81d7059607740f081ef03ee07e42c5850706ce16342c7846d09ca09222c7c00704b214041a384fc8b1b00040058009002a000c007800700260e141c3838907160e5c2108423071a0e3c1ce83e5079e104c24c8497046208cc11a8237047e090c126825304ae053412f826302a6055c0ad826702be058c0b4816f02ea09dc0bd8283030206240c8804303fa077c0ec82c503960adc0de81b5035a0a8c0d28293052a068c0c982a1031606ac0c181b3050a06ec13e82b504820af425d82548b1700040058009002a000c007800700260e141c3838907160e5c2108423071a0e3c1ce83e5079e104c24c8497046208cc11a8237047e090c126825304ae053412f826302a6055c0ad826702be058c0b4816f02ea09dc02181fd03be076416281cb056e06f40da81ad054606942c4814506d60da412c84bd08da0904124827d052a0a140c9818b030516260a181408b0f00040058009002a000c007800700260e141c3838907160e5c210838d071e0e741f283cf0826125c1188233046a08dc11f8243049a094c0a6825f04c6054c0ab815b04ce057c0b1816902de05d413b817b050606040c481910332068414f81a9036206e415981c905760ad412a81bb097606cc12081ab04fa0a8414281a30306066c0c9818a8b0b00040058009002a000c007800700260e141c3838907160e5c2108423071a0e3c1ce83e5079e104c24d8499092e08c41198235046e08fc121824d04a6095c0a6825f04c6054c0ab815b04ce057c0b1816902de05d413b817b050606040c481910332068414f804303fa077c0ec82c503960adc0de81b5054e0aa40d982a10376068c15a819b0392064c161818b03ae0b2c0c181dd050a078413e81f90482141c25e836b04b1) (ReplayFast.packedGroup 4 0x64c0cd82950346092415083630552093a2c4c0010016002400a8003001e001c0098005070a0e1c1c4838b072e1084211838d071e0e741f283cf0826126c24c8497007a08c41198235046e08fc121824d04a6095c0a6825f04c6054c0ab815b04ce057c0b1816902de05d413b817b050606040c481910332068414f81a9036206e415981c70582010c0fe81df0b12161412d858d06da0b2416581dd058607840e4858703ea0ad411581bb036606ac15382a1049e068c1b0836303360a4c0a4824903260864206818b027a0a2c197833f048a0cec27c458f8002002c00480150006003c0038013000a0e141c3838907160e5c2108423071a0e3c1ce83e5079e104c24d8499092e00f41188233046a08dc11f8243049a094c12b814d04be098c0a9815702b6099c0af816302d205bc0ba827702f60a0c0c08189032206640d0829f0b12161412d858d06da0dbc2c7825900f607dc04281e100fa07740eb82c30392161c15a822b06aa06ec0d982a7049e0d840a48219027a0cbc19f84f88b0b00040058009002a000c007800700260e141c3838907160e5c2108423071a0e3c1ce83e5079e104c24c8497046208cc11a8237047e090c126825304ae053412f826302a6055c0ad826702be058c0b4816f02ea09dc0bd8283030206240c881990342)) (q (ReplayFast.packedGroup 2 0x1c0098385070e0e241c583970842108c1c6838f073a0f941e784130936126424b8231046608d411b823f048609341298257029a097c131815302ae056c133815f02c605a40b7817504ee010c0fe81df03b20b140e582b7037a06d40d682a3034a161412d858d0b12163c25e846d048209f414281830316) (ReplayFast.packedGroup 0 0x10016002400a8003001e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_13 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_13).2 = 0x28000000102000000000000002201008100000080010000010500000080010220 := by rfl
theorem last_13 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x28000000102000000000000002201008100000080010000010500000080010220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_13 ok_13
set_option maxRecDepth 65536 in
private def pr_14 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0x5142cc825b05a2075c16181c9056a06ec0d981ab0542068c0cd8193031616542cd82c1059209641ab858d03420a7c0d481b103720acc15d82550976090413d828303020a2c0c482450322103414982488b3700040058009002a000c007800700260e141c3838907160e5c210838d071e0e741f283cf0826125c1188235046e08fc121824d04a605340a7826102a205540ac826502ba05840b3816d02e609d40bc828102fe061c0c78197033e0a740d381af036e0ac40e382b9056609540dc84bb036209040d4827b053e0a0c0d08181033206440c445998002002c00480150006003c0038013000a0e141c3838907160e5c2108423071a0e3c1ce83e5079e104c24c8497046208d411b823f048609341298257029a053c130815102aa0564132815d02c2059c0b6817304ea010c0fe81df0b2e05141ae8599056a06ec0d981ab0542068c0cd8193031616542cd836b06e20dbc12c859f0b0e0b2c0d881a1058606e414f82b3054e071c15d824f05820bf4164859103ba0a0c0f0827b03e6090427584bb066209522cdc0010016002400a800700260014008838b08460f9424c824304ae165c0a2814707a2166c161859d0b12093c17e85910506163c09f821902920bfc1b2858a8b23000c0078397082609342cb8145030206240c881990342164414f459d8002002c00480150006003c0038013000a00441c582d7072e108421183e50826126c24c8497007a090c126825304ae165c0a2814705c60f44115832b06ce16742cf81b103720acc0e382c1059207740f081e703ea07e426885070b0a052410c813d027e0eb42c784f705060cc40c0824f03120a9c0c8829f034206622cfc0010016000c0078385070e0e241c58397071a0e3c1ce83e5079e104c1188235046e08fc121824d029a053c130815102aa0564132815d02c2059c0b6817304ea05e4140817f030e063c0cb819f053a165c0a281a9054a0a7c12781a10b0e0d8c2c6459d8002002c0038013000a00441c2838905ae10842cb814505c609642c9835500ba01bc03d805f00e20214022806100fa134427c83ab067e133a2cdc04303fa077c0eb82cb03ba164c0fb81e08b2b00040058003001e0e141c3838907160bbc1c6838f073a0f941e78231046a08dc11f8243029a053c130815102aa0564132815d02c2059c0b6817304ea12f42358241048a09ec14582828b33002400a800700260014211849904ae010c0fe81df03b20b140e482bd0586075c16581dd03c207d40fb85990b2612fc2ca825506560d9c27b834109e5166600480050b2e05141b5837104b212fc2ca8255065613dc1a084f28b2f050c0a045958002002c00480150006003c0038013070a0e1c1c4838b05de0e5c2108423071a0e3c1ce83e5079e104c24c8497046208d411b823f048609341298257029a053c130815102aa0564132815d02c2059c0b6817304ea010c0fe81df03b20b140e582b7037a06d425f84bd08d609541208245066209ec127828305520a2c150818b0346066c0c94593800e0964280834709f916460008003001e0b6417682ef072e104c12681ab054e0a8412781a30532066c149819303160a2c122840f081a092c124831106c60da427784e500d601c4032458f8002002c00a8003001e00441c2838707120b741c6838f073a0f3c2608017046208d411b823f029a053c130815102aa0564132815d02c2059c0b6817304ea07fc0bd827b04ee09040ba83d907c20f7c0b7853702d2042c0b1811504d203d411c83bf0762147a2c6c0010016000c0078385070e0e241c582ef071a0e3c1ce83e5079e08c411a8237047e090c0a6814f04c205440aa815904ca05740b0816702da05cc13a8179050205fc0c3818f03320a440c882490312103414482448b1300040058009002a000c007800700260e141c3838907160e5c210838d071e0e741f283cf0826125c1188235046e08fc121824d04a605340a7826102a205540ac826502ba05840b3816d02e609d40bc828102fe061c0c78197033e0a7415282a703620a7c0dc81a10566066415d819104aa062425d818104820a0c13d458b80120054001800f000e004c1cb84210846104c24d8499092e093412982570b16161c2c481a1049e0a7c27581a900d607cc0d8807103c206e403381dd0566141c0eb81c706d60b0c16082bb0592095425f82588b17002400a8007002610842118499092e094c12b804303fa077c0ec82c506de16140d981bb056a072415e82c304aa075c16584bf03ba09640f081f70a020d1c27e458980120054001800f000e004c1cb84210846104c24d8499092e09341298257008607f40ef81d9058a161c0d0829f054e06cc0dd82b503920af4161825503ae0b2c25f81dd04b207841b581f90a0d161e000800b00120054001800f070a0e1c1c4838b05b20bb4177838d071e0e741f283cf093608c411a8237047e090c0a6814f04c205440aa815904ca05740b0816702da05cc13a8179050205fc0c3818f03320a440c8818905120914206824906d2141c2728081010a01e22c2c0010016000c0078385070e0e241c582ef072e0e341c7839d07ca0f3c2098231046a08dc11f8243049a05340a7826102a205540ac826502ba05840b3816d02e609d40bc828102fe061c0c7836106be093c153829f0342066414881910492062420682890489) (ReplayFast.packedGroup 4 0x2002c00480150006003c0038013000a0e141c3838907160e5c2108423071a0e3c1ce83e5079e104c24d8499092e08c411a8237047e090c126825304ae05340a7826102a205540ac826502ba05840b3816d02e609d40bc828102fe061c0c78197033e0a7402181fd0b32096c28282d1009a075c02f82c300ba072415a81bb036606ac15081a30336064c0c585950b2e164c16482c1038e166c159832b0372161c0d882a5049d165e000800b00120054001800f000e004c0028385070e0e241c583970842108c1c6838f073a0f941e784130936126424b8231046a08dc11f8243049a094c12b814d029e09840a8815502b209940ae816102ce05b40b9827502f20a040bf8187031e065c0cf829d008607f42cb81450b32096c16881d70586072415a81bb036606ac15081a30336064c0c585950b3e0cac2c3824f054a0a9c0d8829f03720684159858d038e0d5c16082c904b1161e00080090006003c003801305ae0e5c21084230b321414026805f00a2016417e833109920bdc276459f8002002c00480150006003c0038013070a0e1c1c4838b05de0e5c2108423071a0e3c1ce83e5079e104c24d8499092e08c411a8237047e090c126825304ae05340a7826102a205540ac826502ba05840b3816d02e609d402181fd0b2e))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_14 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_14).2 = 0x28000000102000000000000002201008140000080010000010500000080020220 := by rfl
theorem last_14 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x28000000102000000000000002201008140000080010000010500000080020220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_14 ok_14
set_option maxRecDepth 65536 in
private def pr_15 : ReplayFast.Prog := (q (ReplayFast.packedGroup 6 0xe5c210838d071e0e741f283cf0826125c1188235046e08fc121824d04a605340a7826102a205540ac826502ba05840b3816d02e609d42c7858507b610f41dc8241027e09ec10c8283029206040c481910332068414f81a9036206e4159858903920aec15a825503760cd40d982a7049d1636000800b00120054001800f000e004c0088385070e0e241c583970842108c1c6838f073a0f941e784130932125c1188235046e08fc121824d04a6095c0a6814f04c205440aa815904ca05740b0816702da05cc13a804303fa077c0ec82c503960adc0de81b5035a0a8c0d2858f0b0a0f6c1dc8241027e09ec10c8283029206040c481910b120a4c14a81a3051e0a8412382a90606093a2c4c0010016002400a8003001e00140088385070e0e241c58395072e0e341c7839d07ca0e4c1d483cf08260e6c24d8019006e00ec1188235046e08fc121824d029a053c130815102aa0564132815d02c2059c0b6817304ea163c0a2814705c60ef41e88585076e0f6c21e83b30772090409f827b04320a0c0a48181031206440cc85930a3a089420d84170b120a840d182990336064c147818b03060a2c142858d04fa0bc413b824502ea103c235816f049615e41368113025e08ec08a8131062603ec08b850f07ea08041f382470a7a0c8c17d831b04521374266804b00be01522c9c0010016002400a8003001e0014008838f073a0e4c1e7839b093612642c78145028e0ef41e8858507b610f41da80bb019e042406680f1022a028407180ef01f215e4253849f0a2a14bc1e283c10a591616000800b00120054001800f000e004c0028011070a0e1c1c4838b072a0e5c210842308560e341c7839d07ca0ea41e784130736126424b8037046208d411b823f048609341298257029a053c130815102aa0564132815d02c2059c0b6817304ea163c0a383bd07a21614120827b050606040c481910332068414f81a9036206e415981c7058207542c982250a3a02ec092858b019a04c41d580b1023615a421c84250a4d164e0008009002a000c00780070026001400882d905da0e541cb842108460e4c1d484130736126c24c8497098a00bc01d824d04a6095c02181fd03be0764162858f028a051c1de83d10b26096c1ae8591086a0e941b2836706e2162c0a4851d0432107409f83af0a1a04cc09d81370b2a1394124829303460a840d58589036608740dd82b503920af4161825503ae0b2c25f856f03ba096411481e103ee13f22cac0010016002400a8007002600141c3838905b2108c24c82570b1e05140a382e300ae019404881ef00be01c404c81e1008e01bc04a81dd09aa075c16483c109a60b0c15d8255097e09641ac85008b27002400a8003001e001c00983970842108c2098499092e09341298257008607f416882cf03ae0b240f082c303de07cc0e482bb056a06ec0d981ab054e0a8412781a303360a4c0c9818b0516164c27582f909e1164e0008003001e004416c82ed072a0e4c1d4839b005e163c0a28147077a0f4410e851101c203c4067851d083a0924272835704b212fc2358255066609122c8c009002a000c0078007002600140088395072e108421183930752104c1cd849b0932125c017824d04a6095c02181fd03be076416281cb056e06f40da81ad054606942c78145028e0ef41e8835d0b22068c15081ab055216240d9824f043a06ec28882b501c2072415e80f10586033c0eb82cb0a3a077420e81e10b0e07e414a850703260dac0c58259051612fc2358245066609522c2c00b00220e4c1d4839b0b1e051c1de83d107c21614085812b022a04c407981170a2a0e4428645918002002c001800f070a0e1c1c4838b071a0e3c1ce83e5079e08c411a8237047e090c0a6814f04c205440aa815904ca05740b0816702da05cc13a824104f60a0c0c08591032206222c4c009002a000c00380130842108c24c849704a6095c02181fd03be076416281cb056e06f40da81ab055216240d9824f05f206ec27882b503e607240f082c303ba075a2c8c0010016002400a8003001e00140088385070e0e241c58395071a0e3c1ce83e507260ea41e7839b093608c411a8237047e090c0a6814f04c205440aa815904ca163c0a383bd07a2066c14981930316060c145828504fa09dc0ba816f02d2058c134858708da103420e82450a3a0bc406781250b1608e4078813107560efc1e580e501de046c2938523093a15e22c3c58f028a161c124458f828605022c3c00506ba161a2c6c0010016000c0078011070a0e1c1c4838d071e0e741e78231046a08dc11f814d029e09840a8815502b209941db83db04720904134827d02c609dc0b4817502dd162e000800b00120054001800f000e004c008842b071e0e741f28393079e0e6c24d8499092e02ec0678109024a033407881150262027405080b101c2038c07380ef01f2046c2b48585087210942c5843d077215e409f84a7093e05042978515028a0f041e2852c8b1700040058009002a000c0078011071a0e741c983a9079e0e6c24b850d0a4e0ebc29245898012005400380130842108c24c849704a6095c02181fd03be076416281cb056e06f40da81ab055206cc12781bb09d60ad40f981c903c20b0c0ee81d68b0f0004004801505b20bb424d836909ca141c03c80850101161600a8011073613041ed83e10a6d) (q (ReplayFast.packedGroup 2 0xc0078007002600441ca842307260ea41cd849b09321314261802d006e095c02181fd0b1e051c1de83d10b0a0ee409f82190292164c28e8225083a106c20c858907e2162c16181d705a2096c2c3858d04360fd42a9850f0152033405b458b8002002c00480150006003c003801300220e141c383890716) (ReplayFast.packedGroup 0 0x9002a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_15 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_15).2 = 0x28000000102002000000000002202008100000080010000010500000081010220 := by rfl
theorem last_15 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x28000000102002000000000002202008100000080010000010500000081010220 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_15 ok_15
set_option maxRecDepth 65536 in
private def pr_16 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x1b0405)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_16 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_16).2 = 0x2000000000000000000000000000000020000 := by rfl
theorem last_16 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_16 ok_16
set_option maxRecDepth 65536 in
private def pr_17 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x484950029)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_17 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_17).2 = 0x8000000000000000000000000000000080000000000000000000000000000000 := by rfl
theorem last_17 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8000000000000000000000000000000080000000000000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_17 ok_17
set_option maxRecDepth 65536 in
private def pr_18 : ReplayFast.Prog := (ReplayFast.packedGroup 0 0x350445)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok_18 : (ReplayFast.runProg 6 (ReplayFast.evenMask 56) (s0_4, ReplayFast.get4 s0_4 0) pr_18).2 = 0x2000000000000000000000000000000020000000000000000000000 := by rfl
theorem last_18 (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000020000000000000000000000 :=
  ReplayFast.finish_target 6 56 (ReplayFast.good4_fromStore2 (Replay.init c)) pr_18 ok_18
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
private theorem unit_pin {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
    exact Bool.eq_false_iff.mpr (fun a => (j6.mp) (eq.mp a))
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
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
  have b15 : plus l z d 15 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 15 = true ↔ (∃ i,(z i).2.val=14 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 14 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j9.mpr trivial)
  have b64 : plus l z d 64 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 64 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j10.mp) (eq.mp a))
  have b128 : plus l z d 128 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j11.mpr trivial)
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j12.mp) (eq.mp a))
  have b28 : plus l z d 28 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 28 = true ↔ (∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 27 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => (j13.mp) (eq.mp a))
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
  by_cases h_108 : (∃ i,(z i).2.val=43 ∧ (z i).1≠(z 0).1)
  ·
    have b108 : plus l z d 108 = true := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 108 = true ↔ (∃ i,(z i).2.val=43 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 43 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact eq.mpr (h_108)
    by_cases h_44 : (∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1)
    ·
      have b44 : plus l z d 44 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 44 = true ↔ (∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 43 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_44)
      exact peel_all [89,217] _ (Reuse27.last_18 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b44,b108]) rfl
    ·
      have b44 : plus l z d 44 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 44 = true ↔ (∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 43 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_44) (eq.mp a))
      by_cases h_127 : (∃ i,(z i).2.val=62 ∧ (z i).1≠(z 0).1)
      ·
        have b127 : plus l z d 127 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 127 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 62 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_127)
        by_cases h_63 : (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1)
        ·
          have b63 : plus l z d 63 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 62 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_63)
          exact peel_all [127,255] _ (Reuse27.last_17 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b63,b127]) rfl
        ·
          have b63 : plus l z d 63 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 62 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_63) (eq.mp a))
          by_cases h_72 : (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1)
          ·
            have b72 : plus l z d 72 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 7 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_72)
            by_cases h_8 : (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1)
            ·
              have b8 : plus l z d 8 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_8)
              exact peel_all [17,145] _ (Reuse27.last_16 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b8,b72]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [5,9,16,24,31,56,58,64,88,103,128,135,145,153,157,205,217,224,255,257] _ (Reuse27.last_15 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12,b15,b28,b29,b32,b44,b51,b64,b67,b72,b76,b78,b102,b108,b112,b127,b128]) rfl
          ·
            have b72 : plus l z d 72 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 7 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_72) (eq.mp a))
            by_cases h_8 : (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1)
            ·
              have b8 : plus l z d 8 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_8)
              exact peel_all [5,9,17,31,56,58,64,88,103,126,128,135,144,153,157,217,224,255,257] _ (Reuse27.last_14 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b15,b28,b29,b32,b44,b51,b63,b64,b67,b72,b76,b78,b108,b112,b127,b128]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [5,9,16,31,56,58,64,88,103,128,135,144,153,157,217,224,255,257] _ (Reuse27.last_13 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b15,b28,b29,b32,b44,b51,b64,b67,b72,b76,b78,b108,b112,b127,b128]) rfl
      ·
        have b127 : plus l z d 127 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 127 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 62 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_127) (eq.mp a))
        by_cases h_63 : (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1)
        ·
          have b63 : plus l z d 63 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 62 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_63)
          exact peel_all [5,9,24,31,56,58,64,88,103,127,128,135,153,157,205,217,224,254,257] _ (Reuse27.last_12 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b15,b28,b29,b32,b44,b51,b63,b64,b67,b76,b78,b102,b108,b112,b127,b128]) rfl
        ·
          have b63 : plus l z d 63 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 63 = true ↔ (∃ i,(z i).2.val=62 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 62 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_63) (eq.mp a))
          by_cases h_72 : (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1)
          ·
            have b72 : plus l z d 72 = true := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 7 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact eq.mpr (h_72)
            by_cases h_8 : (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1)
            ·
              have b8 : plus l z d 8 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_8)
              exact peel_all [17,145] _ (Reuse27.last_11 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b8,b72]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [5,9,16,24,31,56,58,64,88,103,126,128,135,145,153,157,205,217,224,254,257] _ (Reuse27.last_10 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12,b15,b28,b29,b32,b44,b51,b63,b64,b67,b72,b76,b78,b102,b108,b112,b127,b128]) rfl
          ·
            have b72 : plus l z d 72 = false := by
              rw [plus,if_pos (by decide)]
              have eq : total l z d 72 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1≠(z 0).1) := by
                rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                change assign z (slot 7 1) = true ↔ _
                rw [cell (p:=z) (by decide) (by decide)]
                simp [Seen,col,layer,pack]
              exact Bool.eq_false_iff.mpr (fun a => (h_72) (eq.mp a))
            by_cases h_8 : (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1)
            ·
              have b8 : plus l z d 8 = true := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact eq.mpr (h_8)
              exact peel_all [5,9,17,24,31,56,58,64,88,103,126,128,135,153,157,205,217,254] _ (Reuse27.last_9 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12,b15,b28,b29,b32,b44,b51,b63,b64,b67,b76,b78,b102,b108,b127]) rfl
            ·
              have b8 : plus l z d 8 = false := by
                rw [plus,if_pos (by decide)]
                have eq : total l z d 8 = true ↔ (∃ i,(z i).2.val=7 ∧ (z i).1=(z 0).1) := by
                  rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
                  change assign z (slot 7 0) = true ↔ _
                  rw [cell (p:=z) (by decide) (by decide)]
                  simp [Seen,col,layer,pack]
                exact Bool.eq_false_iff.mpr (fun a => (h_8) (eq.mp a))
              exact peel_all [5,9,16,24,31,56,58,64,88,103,126,128,135,144,153,157,205,217,224,254,257] _ (Reuse27.last_8 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b8,b12,b15,b28,b29,b32,b44,b51,b63,b64,b67,b72,b76,b78,b102,b108,b112,b127,b128]) rfl
  ·
    have b108 : plus l z d 108 = false := by
      rw [plus,if_pos (by decide)]
      have eq : total l z d 108 = true ↔ (∃ i,(z i).2.val=43 ∧ (z i).1≠(z 0).1) := by
        rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
        change assign z (slot 43 1) = true ↔ _
        rw [cell (p:=z) (by decide) (by decide)]
        simp [Seen,col,layer,pack]
      exact Bool.eq_false_iff.mpr (fun a => (h_108) (eq.mp a))
    by_cases h_44 : (∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1)
    ·
      have b44 : plus l z d 44 = true := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 44 = true ↔ (∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 43 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact eq.mpr (h_44)
      by_cases h_100 : (∃ i,(z i).2.val=35 ∧ (z i).1≠(z 0).1)
      ·
        have b100 : plus l z d 100 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 100 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 35 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_100)
        by_cases h_36 : (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1)
        ·
          have b36 : plus l z d 36 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 35 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_36)
          exact peel_all [73,201] _ (Reuse27.last_7 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b36,b100]) rfl
        ·
          have b36 : plus l z d 36 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 35 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_36) (eq.mp a))
          exact peel_all [5,6,9,24,31,56,58,64,72,89,103,128,135,153,157,201,205,216,224,257] _ (Reuse27.last_6 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b3,b4,b12,b15,b28,b29,b32,b36,b44,b51,b64,b67,b76,b78,b100,b102,b108,b112,b128]) rfl
      ·
        have b100 : plus l z d 100 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 100 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 35 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_100) (eq.mp a))
        by_cases h_36 : (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1)
        ·
          have b36 : plus l z d 36 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 35 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_36)
          exact peel_all [5,9,24,31,56,58,64,73,89,103,128,135,153,157,205,216,224,257] _ (Reuse27.last_5 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b15,b28,b29,b32,b36,b44,b51,b64,b67,b76,b78,b102,b108,b112,b128]) rfl
        ·
          have b36 : plus l z d 36 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 36 = true ↔ (∃ i,(z i).2.val=35 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 35 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_36) (eq.mp a))
          exact peel_all [5,9,24,31,56,58,64,72,89,103,128,135,153,157,200,205,216,224,257] _ (Reuse27.last_4 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b15,b28,b29,b32,b36,b44,b51,b64,b67,b76,b78,b100,b102,b108,b112,b128]) rfl
    ·
      have b44 : plus l z d 44 = false := by
        rw [plus,if_pos (by decide)]
        have eq : total l z d 44 = true ↔ (∃ i,(z i).2.val=43 ∧ (z i).1=(z 0).1) := by
          rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
          change assign z (slot 43 0) = true ↔ _
          rw [cell (p:=z) (by decide) (by decide)]
          simp [Seen,col,layer,pack]
        exact Bool.eq_false_iff.mpr (fun a => (h_44) (eq.mp a))
      by_cases h_84 : (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1)
      ·
        have b84 : plus l z d 84 = true := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 19 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact eq.mpr (h_84)
        by_cases h_20 : (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1)
        ·
          have b20 : plus l z d 20 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 19 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_20)
          exact peel_all [41,169] _ (Reuse27.last_3 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl <;> simp [b20,b84]) rfl
        ·
          have b20 : plus l z d 20 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 19 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
          exact peel_all [24,31,40,64,103,128,135,153,157,169,205,216,224,257] _ (Reuse27.last_2 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b12,b15,b20,b32,b51,b64,b67,b76,b78,b84,b102,b108,b112,b128]) rfl
      ·
        have b84 : plus l z d 84 = false := by
          rw [plus,if_pos (by decide)]
          have eq : total l z d 84 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1≠(z 0).1) := by
            rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
            change assign z (slot 19 1) = true ↔ _
            rw [cell (p:=z) (by decide) (by decide)]
            simp [Seen,col,layer,pack]
          exact Bool.eq_false_iff.mpr (fun a => (h_84) (eq.mp a))
        by_cases h_20 : (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1)
        ·
          have b20 : plus l z d 20 = true := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 19 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact eq.mpr (h_20)
          exact peel_all [5,9,24,31,41,56,58,64,88,103,128,135,153,157,168,205,216,224,257] _ (Reuse27.last_1 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b15,b20,b28,b29,b32,b44,b51,b64,b67,b76,b78,b84,b102,b108,b112,b128]) rfl
        ·
          have b20 : plus l z d 20 = false := by
            rw [plus,if_pos (by decide)]
            have eq : total l z d 20 = true ↔ (∃ i,(z i).2.val=19 ∧ (z i).1=(z 0).1) := by
              rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
              change assign z (slot 19 0) = true ↔ _
              rw [cell (p:=z) (by decide) (by decide)]
              simp [Seen,col,layer,pack]
            exact Bool.eq_false_iff.mpr (fun a => (h_20) (eq.mp a))
          exact peel_all [5,9,24,31,40,56,58,64,88,103,128,135,153,157,168,205,216,224,257] _ (Reuse27.last_0 (plus l z d) c0) (by intro k hk; simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b2,b4,b12,b15,b20,b28,b29,b32,b44,b51,b64,b67,b76,b78,b84,b102,b108,b112,b128]) rfl
