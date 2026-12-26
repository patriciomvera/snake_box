import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1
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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4522433)) (.fork (leaf 4309349) (leaf 46734412128261)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4489617) (leaf 101716973625397))) (.fork (.fork (leaf 39729766433) (leaf 138003676356763)) (.fork (leaf 83022725570691) (leaf 121509793849541))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (.fork (leaf 466329117457) (leaf 66526426882121))) (.fork (.fork (leaf 85214231748627) (leaf 128108474212521)) (.fork (leaf 119307817394327) (leaf 56007327)))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712)) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 57842559) (leaf 130303738880045)) (.fork (leaf 62129454243881) (leaf 52615184480))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide)) (by decide +kernel)),⟨(incC true 23 47 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 51 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel)),(carry (missingC h 47 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42548682827) (.fork (leaf 130306960629837) (leaf 68727329300533))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761)) (.fork (leaf 136903762043033) (leaf 107211444477955)))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 69826572574799)) (.fork (leaf 139104396091565) (leaf 86322065858587))) (.fork (.fork (leaf 54516201) (leaf 132505178595529)) (.fork (leaf 931005867666333557036501762136) (leaf 72018749857795))))) :=
  ⟨⟨⟨(carry (bothC h 36 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [110, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 97, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 73, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95119232770093) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 65427854876711)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)))) (.fork (.fork (.fork (leaf 52232641437727) (leaf 41206341687)) (.fork (leaf 114912724033677) (leaf 4292977))) (.fork (.fork (leaf 112706183602189) (leaf 1064700371882249584611865772078)) (.fork (leaf 87421576536091) (leaf 59930162339885))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)) (by decide +kernel)),(carry (bothC h 26 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [46, 6, 102] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 103915996946589))) (.fork (.fork (leaf 62127843434513) (leaf 140204310192311)) (.fork (leaf 124806583574659) (leaf 475457037097)))) (.fork (.fork (leaf 4588029) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (.fork (leaf 43433863667727) (leaf 4407735)) (.fork (leaf 43219853397) (leaf 772530199529286403885239697432))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel)),⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [127, 107, 91] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)) (by decide +kernel)),⟨(carry (missingC h 59 (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 41 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 827006209981051255051862458382) (leaf 138005018599635))) (.fork (.fork (leaf 106113677893777) (leaf 1074605100974805312646807699506)) (.fork (leaf 38118957065) (leaf 34636831121435)))) (.fork (.fork (.fork (leaf 4538825) (leaf 56728311)) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(monoC true 22 8 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 12 4 (by decide)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440491) (.fork (leaf 53332555800661) (leaf 139105066770555))) (.fork (.fork (leaf 4407763) (leaf 4391291)) (.fork (leaf 452503003883) (leaf 69825498701911)))) (.fork (.fork (.fork (leaf 601) (leaf 109412615250051)) (.fork (leaf 911196409186092210184163819568) (leaf 4506095))) (.fork (.fork (leaf 4489629) (leaf 467537224469)) (.fork (leaf 4555263) (leaf 67627146567755))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)) (by decide +kernel)),(incC true 24 49 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (.fork (leaf 673) (leaf 44535523155985))) (.fork (.fork (leaf 140204444672183) (leaf 4506029)) (.fork (leaf 4538837) (leaf 113812943986823)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 25840603766799)) (.fork (leaf 42817151055) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 132503030833321)) (.fork (leaf 67626072629275) (leaf 136903762026649))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 123 [124, 127, 91] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 16 32 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 26 52 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 107213323526147) (.fork (leaf 4563499) (leaf 54696447))) (.fork (.fork (leaf 132505178579145) (leaf 4489723)) (.fork (leaf 4374829) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 4325757) (.fork (leaf 51809779796) (leaf 56630687899719))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42145980485) (leaf 110511187370119))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(monoC true 11 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)) (by decide +kernel)),⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel)),(monoC true 15 7 (by decide))⟩,⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912723574861) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 62125695672337) (leaf 119311441764505)) (.fork (leaf 4456857) (leaf 56367819)))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 62127843418129)) (.fork (leaf 100616656707719) (leaf 476933612333))) (.fork (.fork (leaf 118211661586583) (leaf 128108608430249)) (.fork (leaf 106115288719541) (leaf 43756789853))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),⟨(monoC true 25 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel)),(monoC true 20 8 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel)),(carry (bothC h 45 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407775) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (.fork (leaf 139104664330421) (leaf 52228882915343)) (.fork (leaf 4440523) (leaf 140203773452463)))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946)) (.fork (leaf 55530505183301) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)) (.fork (leaf 4374827) (leaf 1049843277505555235159850156072))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel)),(monoC true 7 2 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (missingC h 16 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(incC true 13 26 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384741) (.fork (leaf 4571561) (leaf 841863304062557166928214507540))) (.fork (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)) (.fork (leaf 4571585) (leaf 49796268086)))) (.fork (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 4227337) (leaf 134702591025205))) (.fork (.fork (leaf 40132468775) (leaf 138003407790235)) (.fork (leaf 109411004637315) (leaf 112706183635021))))) :=
  ⟨⟨⟨(endC h 49 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),(carry (missingC h 26 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 122, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407791) (.fork (leaf 1020129090227928585098253926428) (leaf 1163737993836125587323841855574))) (.fork (.fork (leaf 136905372803241) (leaf 136901614280873)) (.fork (leaf 871577491081897872010833952800) (leaf 44964896879)))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 4440533)) (.fork (leaf 66527500754985) (leaf 42682916941))) (.fork (.fork (leaf 31339772813353) (leaf 53565813)) (.fork (leaf 1138976170883397857448144502860) (leaf 57465681))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 54 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel)),(carry (bothC h 37 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(monoC true 26 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 16480603444543774819) (leaf 817101480593356629586108497930)) (.fork (leaf 130307497500845) (leaf 120407060602907)))) (.fork (.fork (.fork (leaf 56548065) (leaf 4374801)) (.fork (leaf 1104319288916514748262704726078) (leaf 54663675))) (.fork (.fork (leaf 4276601) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4292909))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide)) (by decide +kernel)),(monoC true 11 3 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 51407077454) (leaf 4473317))) (.fork (.fork (leaf 453979579121) (leaf 42334217707533)) (.fork (leaf 4571573) (leaf 623)))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 121510062301325)) (.fork (leaf 4358513) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 62125695672361) (leaf 4473321)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),⟨(carry (missingC h 38 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 15 31 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 42686259806) (leaf 113811198697607))) (.fork (.fork (leaf 444985893593) (leaf 1242966761957119472988094644342)) (.fork (leaf 100617059377319) (leaf 58203051)))) (.fork (.fork (.fork (leaf 457201197817) (leaf 4522423)) (.fork (leaf 647) (leaf 1183538385630951721292142985310))) (.fork (.fork (leaf 55528894341157) (leaf 69826975162455)) (.fork (leaf 136905641205941) (leaf 106113677861009))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 4 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 115, 107, 91, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel)),(monoC true 30 10 (by decide))⟩⟩⟩,⟨⟨⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 103, 79, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 43] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57662313) (.fork (leaf 575) (leaf 99509896388629))) (.fork (.fork (leaf 4530727) (leaf 140203907735727)) (.fork (leaf 464852542219) (leaf 99515801968661)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 990414902064898750246514917392) (leaf 4292907))) (.fork (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))))) :=
  ⟨⟨⟨(monoC true 27 10 (by decide)),⟨(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 10, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 9 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 74, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 41 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4276565) (.fork (leaf 140204578660475) (leaf 4522451))) (.fork (.fork (leaf 117111747322053) (leaf 61029808365639)) (.fork (leaf 50601672770) (leaf 99516339658901)))) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415)) (.fork (leaf 4972718) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4571549) (leaf 57105189)) (.fork (leaf 4407767) (leaf 68727060930605))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 32 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide)) (by decide +kernel)),(monoC true 24 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 4325729) (leaf 45636067449)) (.fork (leaf 69823216672815) (leaf 113809185431687)))) (.fork (.fork (.fork (leaf 58022805) (leaf 4235779)) (.fork (leaf 4489725) (leaf 4211071))) (.fork (.fork (leaf 127007083520135) (leaf 53823291506)) (.fork (leaf 641) (leaf 128106594902153))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide)) (by decide +kernel)),(carry (missingC h 56 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 69827109511271) (.fork (leaf 4588017) (leaf 88521223381137))) (.fork (.fork (leaf 57613155) (leaf 22541129293829)) (.fork (leaf 132503030833297) (leaf 4432411)))) (.fork (.fork (.fork (leaf 4456905) (leaf 464449839883)) (.fork (leaf 129207986053219) (leaf 137997098901619))) (.fork (.fork (leaf 130303739076653) (leaf 4588027)) (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (missingC h 44 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 631) (.fork (leaf 110511187435657) (leaf 437334549187))) (.fork (.fork (leaf 121509793800269) (leaf 68727597867061)) (.fork (leaf 1228113899115946189564484649072) (leaf 76425118900227)))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 4260169)) (.fork (leaf 138004481728715) (leaf 4538777))) (.fork (.fork (leaf 124801482776611) (leaf 132505178595533)) (.fork (leaf 100617059360903) (leaf 58399683))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 69, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)) (by decide +kernel)),(monoC true 31 11 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 11545476112387) (.fork (leaf 96218744217647) (leaf 53332287348809))) (.fork (.fork (leaf 140204578824383) (leaf 747768376060085868192602570766)) (.fork (leaf 132506789388457) (leaf 655)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 4211023)) (.fork (leaf 473577759523) (leaf 99517816021045))) (.fork (.fork (leaf 583) (leaf 101716972740661)) (.fork (leaf 83022322917507) (leaf 1223161534422098876556561989742))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩,⟨(incC true 28 56 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 90, 92] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 88521223397517) (.fork (leaf 56908557) (leaf 48856629288))) (.fork (.fork (leaf 46734143692805) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (leaf 4424105)))) (.fork (.fork (.fork (leaf 58384761) (leaf 4555177)) (.fork (leaf 140204713140347) (leaf 4243835))) (.fork (.fork (leaf 4555201) (leaf 55530505150469)) (.fork (leaf 4473315) (leaf 4506001))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)) (by decide +kernel)),⟨(monoC true 23 8 (by decide)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(endC h 59 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 138003407855771))) (.fork (.fork (leaf 91818818592899) (leaf 105015105871919)) (.fork (leaf 4432411) (leaf 136905372803273)))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248)) (.fork (leaf 665) (leaf 4555253))) (.fork (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)) (.fork (leaf 66527500755017) (leaf 52883652708))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 49 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 68727329169461))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)) (.fork (leaf 106114751783085) (leaf 1129071441495703231432567619656)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 132507057627309) (leaf 86322065793051))) (.fork (.fork (leaf 56531679) (leaf 4309265)) (.fork (leaf 1104319288879598739917588643902) (leaf 72019286728707))))) :=
  ⟨⟨⟨(incC true 16 32 5 (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)) (by decide +kernel)),(monoC true 26 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 69, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 55401045))) (.fork (.fork (leaf 24740152582149) (leaf 4522421)) (.fork (leaf 615) (leaf 139103053652125)))) (.fork (.fork (.fork (leaf 114912724033613) (leaf 4309361)) (.fork (leaf 1064700371365736244199323451438) (leaf 68726792233005))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54303183) (.fork (leaf 4407759) (leaf 53331750395977))) (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 4325759) (leaf 54494462076)))) (.fork (.fork (.fork (leaf 457066963705) (leaf 645)) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603))) (.fork (.fork (leaf 57645927) (leaf 40134925950981)) (.fork (leaf 4407731) (leaf 68725718556749))))) :=
  ⟨⟨⟨(monoC true 9 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 17 35 6 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 52229017165851))) (.fork (.fork (leaf 4587977) (leaf 132507192058031)) (.fork (leaf 464718308107) (leaf 46732801122309)))) (.fork (.fork (.fork (leaf 129208120270947) (leaf 54876693)) (.fork (leaf 4210987) (leaf 132505178546321))) (.fork (.fork (leaf 137997233119347) (leaf 48934106603603)) (.fork (leaf 58384717) (leaf 4489643))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 90] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)) (by decide +kernel)),(monoC true 12 5 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)) (by decide +kernel))⟩,⟨(endC h 37 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 4440531) (leaf 124808194449539))) (.fork (.fork (leaf 134705812644067) (leaf 98416693764227)) (.fork (leaf 4342025) (leaf 53332690001951)))) (.fork (.fork (.fork (leaf 40669405231) (leaf 965653078595662189055595044870)) (.fork (leaf 121509793849421) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 4522397) (leaf 57088803)) (.fork (leaf 66526426865737) (leaf 4588031))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [101, 110, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 3 (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 1208304440598833875861399470184) (leaf 56171187))) (.fork (.fork (leaf 45501833335) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361)))) (.fork (.fork (.fork (leaf 58006419) (leaf 4555181)) (.fork (leaf 4440573) (leaf 4587989))) (.fork (.fork (leaf 62129454227497) (leaf 43432789811215)) (.fork (leaf 53332690018385) (leaf 639))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124, 100, 84, 52] (by decide)) (by decide +kernel)),(monoC true 19 7 (by decide))⟩⟩,⟨⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 106114751766673) (leaf 53332555767885))) (.fork (.fork (leaf 16480616639220310139) (leaf 45631544647683)) (.fork (leaf 4407743) (leaf 46843117578)))) (.fork (.fork (.fork (leaf 448073278175) (leaf 114912724066449)) (.fork (leaf 58384685) (leaf 130304007577645))) (.fork (.fork (leaf 4522491) (leaf 1158785629363639204299945443412)) (.fork (leaf 4358525) (leaf 51944013910))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 11 22 5 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel))⟩,⟨(endC h 21 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 131407277777123) (.fork (leaf 454248047345) (leaf 629))) (.fork (.fork (leaf 110512261111943) (leaf 67627683438675)) (.fork (leaf 822024830477183337389646970892) (leaf 138004616012003)))) (.fork (.fork (.fork (leaf 4473241) (leaf 461765157637)) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (.fork (leaf 114912858317001) (leaf 62128917192777)) (.fork (leaf 4407799) (leaf 58383297))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)) (by decide +kernel)),⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 0 (by decide)) (by decide +kernel)),(monoC true 31 10 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 105015105904687) (.fork (leaf 66526426882133) (leaf 140204578889919))) (.fork (.fork (leaf 136905372803301) (leaf 55958169)) (.fork (leaf 101717107974313) (leaf 653)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 53942691) (leaf 134705544077493))) (.fork (.fork (leaf 653673446877058986333161201670) (leaf 99513654485013)) (.fork (leaf 4456921) (leaf 4596271))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide)) (by decide +kernel)),(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [10, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 1 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 52231030431771) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 990414901474535384244131266576) (leaf 55056939)))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 137996964552795)) (.fork (leaf 4391251) (leaf 4456953))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954)) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),⟨(monoC true 23 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 5 (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 95115071070253) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (.fork (leaf 4555235) (leaf 4571537)) (.fork (leaf 452368769771) (leaf 4260105)))) (.fork (.fork (.fork (leaf 599) (leaf 91819355463811)) (.fork (leaf 911196409186092209084383756336) (leaf 4456943))) (.fork (.fork (leaf 53332287332425) (leaf 4210991)) (.fork (leaf 85218258313243) (leaf 132506789159081))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel)),⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 4 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 119309428007063) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 671)) (.fork (leaf 473980461859) (leaf 4440493)))) (.fork (.fork (.fork (leaf 4473301) (leaf 57731273269289)) (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 1138976170883411369896696709196) (leaf 4456945))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [75, 92, 108] (by decide)) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 28 56 11 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),(monoC true 5 3 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 470758843163) (.fork (leaf 106114751766697) (leaf 67626341195803))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503)) (.fork (leaf 16476099295160590435) (leaf 44535523156043)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 54680061) (leaf 4301323)) (.fork (leaf 4407803) (leaf 4268551))))) :=
  ⟨⟨⟨(incC true 26 52 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel)),⟨(incC true 21 42 8 (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 11 4 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56630151028807) (.fork (leaf 4506085) (leaf 55433817))) (.fork (.fork (leaf 110510650499207) (leaf 435857973953)) (.fork (leaf 121510062301261) (leaf 4391281)))) (.fork (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 851768033450220264447797690392) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 56351433) (leaf 5218911)) (.fork (leaf 62128917192781) (leaf 96218610196615))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 110, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 25 8 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 476799378221) (.fork (leaf 96218744414255) (leaf 136904835915977))) (.fork (.fork (leaf 55827081) (leaf 4555191)) (.fork (leaf 43488321625) (leaf 69826975162423)))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 472369652513)) (.fork (leaf 4522419) (leaf 38655893521))) (.fork (.fork (leaf 99513654550581) (leaf 1168690358751333830316596461656)) (.fork (leaf 114912858317003) (leaf 132507191861423))))) :=
  ⟨⟨⟨(incC true 30 61 10 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 43 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)) (by decide +kernel)),(carry (bothC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112, 100, 124, 44] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 54431396159491) (leaf 55024167))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 69825498701855))) (.fork (.fork (leaf 139103053717709) (leaf 53002939)) (.fork (leaf 121510062301381) (leaf 4227441))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)) (by decide +kernel)),(monoC true 13 3 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel)),(incC true 2 4 1 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 467805692693) (.fork (leaf 66526963769417) (leaf 26941189365777))) (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399)))) (.fork (.fork (leaf 681) (.fork (leaf 62128917192783) (leaf 475322802985))) (.fork (.fork (leaf 4522493) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283))))) :=
  ⟨⟨⟨(incC true 24 49 9 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(incC true 29 59 10 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66524279119913) (.fork (leaf 53746059) (leaf 54428711542787))) (.fork (.fork (leaf 138005152948451) (leaf 106113677893785)) (.fork (leaf 40133315338245) (leaf 68725987057741)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 4473289)) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (.fork (leaf 133606032564323) (leaf 132505178579089)) (.fork (leaf 137997098901611) (leaf 1158778375661147563935220793428))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)) (by decide +kernel)),⟨(monoC true 6 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel))⟩,⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66528037642343) (.fork (leaf 100615582834823) (leaf 42414448713))) (.fork (.fork (leaf 130305886822477) (leaf 66528306044981)) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (leaf 80823165411331) (leaf 62129856897103)) (.fork (leaf 138004481728683) (leaf 4571545))) (.fork (.fork (leaf 56498907) (leaf 4227345)) (.fork (leaf 124802288148579) (leaf 54483429))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 73, 1] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 5 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 114912858316945) (.fork (leaf 62128917192721) (leaf 478410187567))) (.fork (.fork (leaf 37933755179011) (leaf 131403384971311)) (.fork (leaf 66526963769431) (leaf 140204578693311)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 112711552966797) (leaf 57826173)) (.fork (leaf 134702322065461) (leaf 91818415939715))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),(incC true 31 62 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel)),(monoC true 18 7 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 121506840682651) (.fork (leaf 466194883345) (leaf 4456897))) (.fork (.fork (leaf 4243813) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 451160662759)))) (.fork (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1228113899115955198964373520496)) (.fork (leaf 470624609051) (leaf 97318524526737))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)) (by decide +kernel)),⟨(incC true 23 47 8 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel)),(endC h 61 true (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 102814874558491) (leaf 463107498759)) (.fork (leaf 4260217) (leaf 58384657)))) (.fork (.fork (.fork (leaf 72020360470531) (leaf 138004481400955)) (.fork (leaf 4243757) (leaf 4440549))) (.fork (.fork (leaf 55417431) (leaf 41743278143)) (.fork (leaf 84122371432583) (leaf 53188935))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)) (by decide +kernel)),(incC true 21 42 7 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel)),(endC h 7 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 15 5 (by decide)),(carry (bothC h 30 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 57252663) (leaf 4587991))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)) (.fork (leaf 124801751228515) (leaf 5014111)))) (.fork (.fork (.fork (leaf 54319569) (leaf 62127843418185)) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 54628696190)) (.fork (leaf 132506789404873) (leaf 55810695))))) :=
  ⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),⟨(monoC true 25 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel)),(monoC true 20 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 9 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 30 61 9 (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)) (by decide +kernel)),(monoC true 17 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473271) (.fork (leaf 43354087511) (leaf 29140078338053))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)) (.fork (leaf 472235418401) (leaf 4440499)))) (.fork (.fork (.fork (leaf 38521659407) (leaf 99513654517813)) (.fork (leaf 1134023806189564056888371396682) (leaf 133606166782051))) (.fork (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)) (.fork (leaf 58384719) (leaf 4506027))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 2 (by decide)) (by decide +kernel)),⟨(carry (bothC h 42 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel))⟩,⟨(incC true 27 55 9 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 6 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel))⟩,⟨(endC h 38 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4243797) (.fork (leaf 140204578791547) (leaf 124808731320451))) (.fork (.fork (leaf 50467438656) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 4374793)))) (.fork (.fork (leaf 134702322327605) (.fork (leaf 4972590) (leaf 4407687))) (.fork (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176)) (.fork (leaf 4538781) (leaf 467671458581))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 6 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (dblC h 22 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)) (by decide +kernel)),(incC true 24 49 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 131404458745903) (.fork (leaf 26941189365801) (leaf 136905775325399))) (.fork (.fork (leaf 62129722662957) (leaf 48933703852041)) (.fork (leaf 460154348287) (leaf 138001528610971)))) (.fork (.fork (.fork (leaf 4292961) (leaf 679)) (.fork (leaf 34638307647519) (leaf 96216999387271))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 4571565)) (.fork (leaf 4465183) (leaf 122610110881991))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 945862961526514563876414799934) (.fork (leaf 118210990497927) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 43433863553039)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)))) (.fork (.fork (.fork (leaf 119310501748873) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 132504104607917))) (.fork (.fork (leaf 16476112489837125755) (leaf 4456895)) (.fork (leaf 127008962797667) (leaf 137997233135739))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 16 32 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel)),(carry (bothC h 39 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 100, 108] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384687) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))) (.fork (.fork (leaf 42280214599) (leaf 92919001391241)) (.fork (leaf 53332555735117) (leaf 138004750229731)))) (.fork (.fork (.fork (leaf 4522393) (leaf 124801482776643)) (.fork (leaf 53331750363153) (leaf 4456951))) (.fork (.fork (leaf 127004935774343) (leaf 478275953455)) (.fork (leaf 140204578824415) (leaf 132506789388489))))) :=
  ⟨⟨⟨(endC h 22 true (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 34 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)) (by decide +kernel)),(incC true 31 62 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 43891023967))) (.fork (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852)) (.fork (leaf 57809787) (leaf 39058595863)))) (.fork (.fork (.fork (leaf 4473305) (leaf 78624276406403)) (.fork (leaf 708149458509379421723259224078) (leaf 88521223397525))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))))) :=
  ⟨⟨⟨(monoC true 18 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel)),(carry (bothC h 46 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 451026428647) (.fork (leaf 4473337) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 58384753) (leaf 4407723)) (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 119311441764563) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003))) (.fork (.fork (leaf 4276489) (leaf 134702859460661)) (.fork (leaf 40266702889) (leaf 109411541508227))))) :=
  ⟨⟨⟨(incC true 13 26 5 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 55 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 28 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 19 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 4440477) (leaf 57072417))) (.fork (.fork (leaf 66526963769429) (leaf 136904835670185)) (.fork (leaf 56154801) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 443375084243) (leaf 1143928535577249675704961974350)) (.fork (leaf 62127843434573) (leaf 57990033))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 53286355050))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel))⟩,⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 8 16 3 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)) (by decide +kernel)),(monoC true 29 8 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel)),(carry (missingC h 52 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 118209782145159) (.fork (leaf 55630449) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 66524279136309) (leaf 1138976170440675999679115264076)) (.fork (leaf 4489713) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 119311307448473)) (.fork (leaf 61029808201775) (leaf 4211019))) (.fork (.fork (leaf 127008827564131) (leaf 447939044063)) (.fork (leaf 4325753) (leaf 58384671))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide)) (by decide +kernel)),⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 51, 113, 115] (by decide)) (by decide +kernel)),(incC true 11 22 4 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel)),(endC h 14 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4292989) (leaf 114912724066501))) (.fork (.fork (leaf 4555237) (leaf 454113813233)) (.fork (leaf 42334217674757) (leaf 92919001325703)))) (.fork (.fork (leaf 130306155323469) (.fork (leaf 67627817787491) (leaf 128107668906181))) (.fork (.fork (leaf 4424089) (leaf 461630923525)) (.fork (leaf 673482905652448238364382052364) (leaf 140200686117047))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)) (by decide +kernel)),(incC true 20 41 7 (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 127] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 445120127705) (.fork (leaf 31338833174537) (leaf 53331750395921))) (.fork (.fork (leaf 58219437) (leaf 53332287348821)) (.fork (leaf 140204578889967) (leaf 457335431929)))) (.fork (.fork (.fork (leaf 4571575) (leaf 649)) (.fork (leaf 4374841) (leaf 139104664461493))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 34636696870927) (leaf 4407755))))) :=
  ⟨⟨⟨(incC true 9 19 5 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 30 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093))) (.fork (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)) (.fork (leaf 55040553) (leaf 137996964618331)))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)) (.fork (leaf 4342101) (leaf 138005018534011))) (.fork (.fork (leaf 97318389293101) (leaf 125908377215173)) (.fork (leaf 65427854876743) (leaf 117110136348821))))) :=
  ⟨⟨⟨(monoC true 23 6 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel)),(endC h 47 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4440501) (.fork (leaf 121510330736797) (leaf 4260209))) (.fork (.fork (leaf 62125695688749) (leaf 86322064891931)) (.fork (leaf 128107668906183) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 69823216607263) (leaf 53331750412305))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4268551) (leaf 4555261))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 77, 78] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel)),(monoC true 29 11 (by decide))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441272983) (leaf 643))) (.fork (.fork (leaf 53762445) (leaf 4440525)) (.fork (leaf 69827109511223) (leaf 138005287166179)))) (.fork (.fork (.fork (leaf 57629541) (leaf 99509896421429)) (.fork (leaf 4465183) (leaf 18144022454287))) (.fork (.fork (leaf 4506057) (leaf 140203907735783)) (.fork (leaf 464584073995) (leaf 47380054034))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [108, 99, 123] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 6 3 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 27 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)) (by decide +kernel))⟩,⟨(incC true 22 44 7 (by decide +kernel)),(carry (missingC h 8 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))) (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 118207768879239)) (.fork (leaf 633) (leaf 110512261243017))) (.fork (.fork (leaf 437468783299) (leaf 112713163448397)) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel)),⟨(monoC true 12 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 4 8 3 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57432909) (.fork (leaf 4276569) (leaf 99517815234611))) (.fork (.fork (leaf 119311441666201) (leaf 89619258433539)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 87421711769627)) (.fork (leaf 56515293) (leaf 4260113))) (.fork (.fork (leaf 54499815) (leaf 127005338427527)) (.fork (leaf 7129) (leaf 1262776220732490710621275799678))))) :=
  ⟨⟨⟨(monoC true 26 7 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 10 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide)) (by decide +kernel))⟩,⟨(limitC h true),(carry (low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 106115288703129) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 473711993635) (leaf 109410601984131)) (.fork (leaf 56924943) (leaf 4489665)))) (.fork (.fork (.fork (leaf 49259331630) (leaf 4407779)) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 28 56 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)) (by decide +kernel))⟩,⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 841863304062557165278745624596) (leaf 4588025))) (.fork (.fork (leaf 4211067) (leaf 4522433)) (.fork (leaf 4309349) (leaf 46734412128261)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4489617) (leaf 101716973625397))) (.fork (.fork (leaf 39729766433) (leaf 138003676356763)) (.fork (leaf 83022725570691) (leaf 121509793849541))))) (.fork (.fork (.fork (leaf 1223161534459014884902751813742) (.fork (leaf 466329117457) (leaf 66526426882121))) (.fork (.fork (leaf 85214231748627) (leaf 128108474212521)) (.fork (leaf 119307817394327) (leaf 56007327)))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 871577492225609516479488327712)) (.fork (leaf 44562194537) (leaf 68723570810925))) (.fork (.fork (leaf 57842559) (leaf 130303738880045)) (.fork (leaf 62129454243881) (leaf 52615184480)))))) (.fork (.fork (.fork (.fork (leaf 42548682827) (.fork (leaf 130306960629837) (leaf 68727329300533))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761)) (.fork (leaf 136903762043033) (leaf 107211444477955)))) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 69826572574799)) (.fork (leaf 139104396091565) (leaf 86322065858587))) (.fork (.fork (leaf 54516201) (leaf 132505178595529)) (.fork (leaf 931005867666333557036501762136) (leaf 72018749857795))))) (.fork (.fork (.fork (leaf 95119232770093) (.fork (leaf 138005018271867) (leaf 130303738617901))) (.fork (.fork (leaf 125908377247941) (leaf 65427854876711)) (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)))) (.fork (.fork (.fork (leaf 52232641437727) (leaf 41206341687)) (.fork (leaf 114912724033677) (leaf 4292977))) (.fork (.fork (leaf 112706183602189) (leaf 1064700371882249584611865772078)) (.fork (leaf 87421576536091) (leaf 59930162339885))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1010224360840220446634527490072) (.fork (leaf 56318661) (leaf 103915996946589))) (.fork (.fork (leaf 62127843434513) (leaf 140204310192311)) (.fork (leaf 124806583574659) (leaf 475457037097)))) (.fork (.fork (leaf 4588029) (.fork (leaf 54225993848) (leaf 55794309))) (.fork (.fork (leaf 43433863667727) (leaf 4407735)) (.fork (leaf 43219853397) (leaf 772530199529286403885239697432))))) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 827006209981051255051862458382) (leaf 138005018599635))) (.fork (.fork (leaf 106113677893777) (leaf 1074605100974805312646807699506)) (.fork (leaf 38118957065) (leaf 34636831121435)))) (.fork (.fork (.fork (leaf 4538825) (leaf 56728311)) (.fork (leaf 4399639) (leaf 125909316427875))) (.fork (.fork (leaf 54860307) (leaf 95119231787051)) (.fork (leaf 1247920940039696207939779362936) (leaf 58384713)))))) (.fork (.fork (.fork (.fork (leaf 4440491) (.fork (leaf 53332555800661) (leaf 139105066770555))) (.fork (.fork (leaf 4407763) (leaf 4391291)) (.fork (leaf 452503003883) (leaf 69825498701911)))) (.fork (.fork (.fork (leaf 601) (leaf 109412615250051)) (.fork (leaf 911196409186092210184163819568) (leaf 4506095))) (.fork (.fork (leaf 4489629) (leaf 467537224469)) (.fork (leaf 4555263) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 1208304440598833874761887842408) (.fork (leaf 673) (leaf 44535523155985))) (.fork (.fork (leaf 140204444672183) (leaf 4506029)) (.fork (leaf 4538837) (leaf 113812943986823)))) (.fork (.fork (.fork (leaf 455724622579) (leaf 25840603766799)) (.fork (leaf 42817151055) (leaf 4506097))) (.fork (.fork (leaf 470893077275) (leaf 132503030833321)) (.fork (leaf 67626072629275) (leaf 136903762026649)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 107213323526147) (.fork (leaf 4563499) (leaf 54696447))) (.fork (.fork (leaf 132505178579145) (leaf 4489723)) (.fork (leaf 4374829) (leaf 1158785629363652716748094996564)))) (.fork (.fork (leaf 4325757) (.fork (leaf 51809779796) (leaf 56630687899719))) (.fork (.fork (leaf 4588005) (leaf 55450203)) (.fork (leaf 42145980485) (leaf 110511187370119))))) (.fork (.fork (.fork (leaf 114912723574861) (.fork (leaf 57285435) (leaf 4407727))) (.fork (.fork (leaf 62125695672337) (leaf 119311441764505)) (.fork (leaf 4456857) (leaf 56367819)))) (.fork (.fork (.fork (leaf 124801751244899) (leaf 62127843418129)) (.fork (leaf 100616656707719) (leaf 476933612333))) (.fork (.fork (leaf 118211661586583) (leaf 128108608430249)) (.fork (leaf 106115288719541) (leaf 43756789853)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (.fork (leaf 94018647187587) (leaf 53926305))) (.fork (.fork (leaf 139104664330421) (leaf 52228882915343)) (.fork (leaf 4440523) (leaf 140203773452463)))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 48453926946)) (.fork (leaf 55530505183301) (leaf 129207851573347))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 450892194535)) (.fork (leaf 4374827) (leaf 1049843277505555235159850156072))))) (.fork (.fork (.fork (leaf 58384741) (.fork (leaf 4571561) (leaf 841863304062557166928214507540))) (.fork (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234)) (.fork (leaf 4571585) (leaf 49796268086)))) (.fork (.fork (.fork (leaf 4506083) (leaf 4538769)) (.fork (leaf 4227337) (leaf 134702591025205))) (.fork (.fork (leaf 40132468775) (leaf 138003407790235)) (.fork (leaf 109411004637315) (leaf 112706183635021))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (.fork (leaf 1020129090227928585098253926428) (leaf 1163737993836125587323841855574))) (.fork (.fork (leaf 136905372803241) (leaf 136901614280873)) (.fork (leaf 871577491081897872010833952800) (leaf 44964896879)))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 4440533)) (.fork (leaf 66527500754985) (leaf 42682916941))) (.fork (.fork (leaf 31339772813353) (leaf 53565813)) (.fork (leaf 1138976170883397857448144502860) (leaf 57465681))))) (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 67626206978075) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 16480603444543774819) (leaf 817101480593356629586108497930)) (.fork (leaf 130307497500845) (leaf 120407060602907)))) (.fork (.fork (.fork (leaf 56548065) (leaf 4374801)) (.fork (leaf 1104319288916514748262704726078) (leaf 54663675))) (.fork (.fork (leaf 4276601) (leaf 72022507954179)) (.fork (leaf 1252872095844639916863203786938) (leaf 4292909)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (.fork (leaf 51407077454) (leaf 4473317))) (.fork (.fork (leaf 453979579121) (leaf 42334217707533)) (.fork (leaf 4571573) (leaf 623)))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 121510062301325)) (.fork (leaf 4358513) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 62125695672361) (leaf 4473321)) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))))) (.fork (.fork (.fork (leaf 106115691372719) (.fork (leaf 42686259806) (leaf 113811198697607))) (.fork (.fork (leaf 444985893593) (leaf 1242966761957119472988094644342)) (.fork (leaf 100617059377319) (leaf 58203051)))) (.fork (.fork (.fork (leaf 457201197817) (leaf 4522423)) (.fork (leaf 647) (leaf 1183538385630951721292142985310))) (.fork (.fork (leaf 55528894341157) (leaf 69826975162455)) (.fork (leaf 136905641205941) (leaf 106113677861009))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 57662313) (.fork (leaf 575) (leaf 99509896388629))) (.fork (.fork (leaf 4530727) (leaf 140203907735727)) (.fork (leaf 464852542219) (leaf 99515801968661)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 990414902064898750246514917392) (leaf 4292907))) (.fork (.fork (leaf 137997233119323) (leaf 1247920940039705221736103870584)) (.fork (leaf 1049843277800734667185862017064) (leaf 58384725))))) (.fork (.fork (.fork (leaf 4276565) (.fork (leaf 140204578660475) (leaf 4522451))) (.fork (.fork (leaf 117111747322053) (leaf 61029808365639)) (.fork (leaf 50601672770) (leaf 99516339658901)))) (.fork (.fork (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415)) (.fork (leaf 4972718) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 4571549) (leaf 57105189)) (.fork (leaf 4407767) (leaf 68727060930605)))))) (.fork (.fork (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 4325729) (leaf 45636067449)) (.fork (leaf 69823216672815) (leaf 113809185431687)))) (.fork (.fork (.fork (leaf 58022805) (leaf 4235779)) (.fork (leaf 4489725) (leaf 4211071))) (.fork (.fork (leaf 127007083520135) (leaf 53823291506)) (.fork (leaf 641) (leaf 128106594902153))))) (.fork (.fork (.fork (leaf 69827109511271) (.fork (leaf 4588017) (leaf 88521223381137))) (.fork (.fork (leaf 57613155) (leaf 22541129293829)) (.fork (leaf 132503030833297) (leaf 4432411)))) (.fork (.fork (.fork (leaf 4456905) (leaf 464449839883)) (.fork (leaf 129207986053219) (leaf 137997098901619))) (.fork (.fork (leaf 130303739076653) (leaf 4588027)) (.fork (leaf 1158785629363652716749034520660) (leaf 52212482138))))))) (.fork (.fork (.fork (.fork (.fork (leaf 631) (.fork (leaf 110511187435657) (leaf 437334549187))) (.fork (.fork (leaf 121509793800269) (leaf 68727597867061)) (.fork (leaf 1228113899115946189564484649072) (leaf 76425118900227)))) (.fork (.fork (.fork (leaf 69826572574823) (leaf 4260169)) (.fork (leaf 138004481728715) (leaf 4538777))) (.fork (.fork (leaf 124801482776611) (leaf 132505178595533)) (.fork (leaf 100617059360903) (leaf 58399683))))) (.fork (.fork (.fork (leaf 11545476112387) (.fork (leaf 96218744217647) (leaf 53332287348809))) (.fork (.fork (leaf 140204578824383) (leaf 747768376060085868192602570766)) (.fork (leaf 132506789388457) (leaf 655)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 4211023)) (.fork (leaf 473577759523) (leaf 99517816021045))) (.fork (.fork (leaf 583) (leaf 101716972740661)) (.fork (leaf 83022322917507) (leaf 1223161534422098876556561989742)))))) (.fork (.fork (.fork (.fork (leaf 88521223397517) (.fork (leaf 56908557) (leaf 48856629288))) (.fork (.fork (leaf 46734143692805) (leaf 935920755438411884356153589818)) (.fork (leaf 4497955) (leaf 4424105)))) (.fork (.fork (.fork (leaf 58384761) (leaf 4555177)) (.fork (leaf 140204713140347) (leaf 4243835))) (.fork (.fork (leaf 4555201) (leaf 55530505150469)) (.fork (leaf 4473315) (leaf 4506001))))) (.fork (.fork (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 138003407855771))) (.fork (.fork (leaf 91818818592899) (leaf 105015105871919)) (.fork (leaf 4432411) (leaf 136905372803273)))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 871577492225609516479488393248)) (.fork (leaf 665) (leaf 4555253))) (.fork (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172)) (.fork (leaf 66527500755017) (leaf 52883652708)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 455456154355) (.fork (leaf 635) (leaf 68727329169461))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 57449295)) (.fork (leaf 106114751783085) (leaf 1129071441495703231432567619656)))) (.fork (.fork (leaf 69826572574767) (.fork (leaf 132507057627309) (leaf 86322065793051))) (.fork (.fork (leaf 56531679) (leaf 4309265)) (.fork (leaf 1104319288879598739917588643902) (leaf 72019286728707))))) (.fork (.fork (.fork (leaf 138004481663099) (.fork (leaf 940910596906454227163330347068) (leaf 55401045))) (.fork (.fork (leaf 24740152582149) (leaf 4522421)) (.fork (leaf 615) (leaf 139103053652125)))) (.fork (.fork (.fork (leaf 114912724033613) (leaf 4309361)) (.fork (leaf 1064700371365736244199323451438) (leaf 68726792233005))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110)))))) (.fork (.fork (.fork (.fork (leaf 54303183) (.fork (leaf 4407759) (leaf 53331750395977))) (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 4325759) (leaf 54494462076)))) (.fork (.fork (.fork (leaf 457066963705) (leaf 645)) (.fork (leaf 827006209981051255601953816590) (leaf 138005018599603))) (.fork (.fork (leaf 57645927) (leaf 40134925950981)) (.fork (leaf 4407731) (leaf 68725718556749))))) (.fork (.fork (.fork (leaf 569) (.fork (leaf 99509627953173) (leaf 52229017165851))) (.fork (.fork (leaf 4587977) (leaf 132507192058031)) (.fork (leaf 464718308107) (leaf 46732801122309)))) (.fork (.fork (.fork (leaf 129208120270947) (leaf 54876693)) (.fork (leaf 4210987) (leaf 132505178546321))) (.fork (.fork (leaf 137997233119347) (leaf 48934106603603)) (.fork (leaf 58384717) (leaf 4489643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578857083) (.fork (leaf 4440531) (leaf 124808194449539))) (.fork (.fork (leaf 134705812644067) (leaf 98416693764227)) (.fork (leaf 4342025) (leaf 53332690001951)))) (.fork (.fork (.fork (leaf 40669405231) (leaf 965653078595662189055595044870)) (.fork (leaf 121509793849421) (leaf 911196408632676376074215096368))) (.fork (.fork (leaf 4522397) (leaf 57088803)) (.fork (leaf 66526426865737) (leaf 4588031))))) (.fork (.fork (.fork (leaf 67627146567723) (.fork (leaf 1208304440598833875861399470184) (leaf 56171187))) (.fork (.fork (leaf 45501833335) (leaf 443509318355)) (.fork (leaf 1143928535060736335292688089166) (leaf 53331750412361)))) (.fork (.fork (.fork (leaf 58006419) (leaf 4555181)) (.fork (leaf 4440573) (leaf 4587989))) (.fork (.fork (leaf 62129454227497) (leaf 43432789811215)) (.fork (leaf 53332690018385) (leaf 639)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (.fork (leaf 106114751766673) (leaf 53332555767885))) (.fork (.fork (leaf 16480616639220310139) (leaf 45631544647683)) (.fork (leaf 4407743) (leaf 46843117578)))) (.fork (.fork (.fork (leaf 448073278175) (leaf 114912724066449)) (.fork (leaf 58384685) (leaf 130304007577645))) (.fork (.fork (leaf 4522491) (leaf 1158785629363639204299945443412)) (.fork (leaf 4358525) (leaf 51944013910))))) (.fork (.fork (.fork (leaf 131407277777123) (.fork (leaf 454248047345) (leaf 629))) (.fork (.fork (leaf 110512261111943) (leaf 67627683438675)) (.fork (leaf 822024830477183337389646970892) (leaf 138004616012003)))) (.fork (.fork (.fork (leaf 4473241) (leaf 461765157637)) (.fork (leaf 140200686117039) (leaf 124802288115811))) (.fork (.fork (leaf 114912858317001) (leaf 62128917192777)) (.fork (leaf 4407799) (leaf 58383297)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105015105904687) (.fork (leaf 66526426882133) (leaf 140204578889919))) (.fork (.fork (leaf 136905372803301) (leaf 55958169)) (.fork (leaf 101717107974313) (leaf 653)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 53942691) (leaf 134705544077493))) (.fork (.fork (leaf 653673446877058986333161201670) (leaf 99513654485013)) (.fork (leaf 4456921) (leaf 4596271))))) (.fork (.fork (.fork (leaf 52231030431771) (.fork (leaf 56892171) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 990414901474535384244131266576) (leaf 55056939)))) (.fork (.fork (.fork (leaf 95111044505643) (leaf 137996964552795)) (.fork (leaf 4391251) (leaf 4456953))) (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954)) (.fork (leaf 841863303177095435342177665044) (leaf 139105067163771)))))) (.fork (.fork (.fork (.fork (leaf 95115071070253) (.fork (leaf 4596271) (leaf 61029942616163))) (.fork (.fork (leaf 4555235) (leaf 4571537)) (.fork (leaf 452368769771) (leaf 4260105)))) (.fork (.fork (.fork (leaf 599) (leaf 91819355463811)) (.fork (leaf 911196409186092209084383756336) (leaf 4456943))) (.fork (.fork (leaf 53332287332425) (leaf 4210991)) (.fork (leaf 85218258313243) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 119309428007063) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 671)) (.fork (leaf 473980461859) (leaf 4440493)))) (.fork (.fork (.fork (leaf 4473301) (leaf 57731273269289)) (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174))) (.fork (.fork (leaf 5218380) (leaf 53582199)) (.fork (leaf 1138976170883411369896696709196) (leaf 4456945))))))) (.fork (.fork (.fork (.fork (.fork (leaf 470758843163) (.fork (leaf 106114751766697) (leaf 67626341195803))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503)) (.fork (leaf 16476099295160590435) (leaf 44535523156043)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 463241732871) (leaf 125909315919971))) (.fork (.fork (leaf 54680061) (leaf 4301323)) (.fork (leaf 4407803) (leaf 4268551))))) (.fork (.fork (.fork (leaf 56630151028807) (.fork (leaf 4506085) (leaf 55433817))) (.fork (.fork (leaf 110510650499207) (leaf 435857973953)) (.fork (leaf 121510062301261) (leaf 4391281)))) (.fork (.fork (.fork (leaf 57269049) (leaf 1064700371882249584611865968782)) (.fork (leaf 851768033450220264447797690392) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 56351433) (leaf 5218911)) (.fork (leaf 62128917192781) (leaf 96218610196615)))))) (.fork (.fork (.fork (.fork (leaf 476799378221) (.fork (leaf 96218744414255) (leaf 136904835915977))) (.fork (.fork (leaf 55827081) (leaf 4555191)) (.fork (leaf 43488321625) (leaf 69826975162423)))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 472369652513)) (.fork (leaf 4522419) (leaf 38655893521))) (.fork (.fork (leaf 99513654550581) (leaf 1168690358751333830316596461656)) (.fork (leaf 114912858317003) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 54431396159491) (leaf 55024167))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 4571563)) (.fork (leaf 140204578398331) (leaf 742796666782183246296282071052)))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 69825498701855))) (.fork (.fork (leaf 139103053717709) (leaf 53002939)) (.fork (leaf 121510062301381) (leaf 4227441)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 467805692693) (.fork (leaf 66526963769417) (leaf 26941189365777))) (.fork (.fork (leaf 62129722466349) (leaf 15935667331822084195)) (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399)))) (.fork (.fork (leaf 681) (.fork (leaf 62128917192783) (leaf 475322802985))) (.fork (.fork (leaf 4522493) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283))))) (.fork (.fork (.fork (leaf 66524279119913) (.fork (leaf 53746059) (leaf 54428711542787))) (.fork (.fork (leaf 138005152948451) (leaf 106113677893785)) (.fork (leaf 40133315338245) (leaf 68725987057741)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 4473289)) (.fork (leaf 56711925) (leaf 47245819920))) (.fork (.fork (leaf 133606032564323) (leaf 132505178579089)) (.fork (leaf 137997098901611) (leaf 1158778375661147563935220793428)))))) (.fork (.fork (.fork (.fork (leaf 66528037642343) (.fork (leaf 100615582834823) (leaf 42414448713))) (.fork (.fork (leaf 130305886822477) (leaf 66528306044981)) (.fork (leaf 4243789) (leaf 1228113899115955196763739390064)))) (.fork (.fork (.fork (leaf 80823165411331) (leaf 62129856897103)) (.fork (leaf 138004481728683) (leaf 4571545))) (.fork (.fork (leaf 56498907) (leaf 4227345)) (.fork (leaf 124802288148579) (leaf 54483429))))) (.fork (.fork (.fork (leaf 114912858316945) (.fork (leaf 62128917192721) (leaf 478410187567))) (.fork (.fork (leaf 37933755179011) (leaf 131403384971311)) (.fork (leaf 66526963769431) (leaf 140204578693311)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 55990941)) (.fork (leaf 106115288703145) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 112711552966797) (leaf 57826173)) (.fork (leaf 134702322065461) (leaf 91818415939715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506840682651) (.fork (leaf 466194883345) (leaf 4456897))) (.fork (.fork (leaf 4243813) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 451160662759)))) (.fork (.fork (.fork (leaf 139105066262651) (leaf 4522489)) (.fork (leaf 4456873) (leaf 58384765))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1228113899115955198964373520496)) (.fork (leaf 470624609051) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 62129856700463) (leaf 817101480593356630685620125706))) (.fork (.fork (leaf 102814874558491) (leaf 463107498759)) (.fork (leaf 4260217) (leaf 58384657)))) (.fork (.fork (.fork (leaf 72020360470531) (leaf 138004481400955)) (.fork (leaf 4243757) (leaf 4440549))) (.fork (.fork (leaf 55417431) (leaf 41743278143)) (.fork (leaf 84122371432583) (leaf 53188935)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (.fork (leaf 57252663) (leaf 4587991))) (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 56335047)) (.fork (leaf 124801751228515) (leaf 5014111)))) (.fork (.fork (.fork (leaf 54319569) (leaf 62127843418185)) (.fork (leaf 1242968575345848894931856703606) (leaf 125906229502117))) (.fork (.fork (leaf 476665144109) (leaf 54628696190)) (.fork (leaf 132506789404873) (leaf 55810695))))) (.fork (.fork (.fork (leaf 4473271) (.fork (leaf 43354087511) (leaf 29140078338053))) (.fork (.fork (leaf 827006209981051255601953849358) (leaf 139104933028021)) (.fork (leaf 472235418401) (leaf 4440499)))) (.fork (.fork (.fork (leaf 38521659407) (leaf 99513654517813)) (.fork (leaf 1134023806189564056888371396682) (leaf 133606166782051))) (.fork (.fork (leaf 137997233119339) (leaf 1247918824308831417896466317432)) (.fork (leaf 58384719) (leaf 4506027))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243797) (.fork (leaf 140204578791547) (leaf 124808731320451))) (.fork (.fork (leaf 50467438656) (leaf 116008879808643)) (.fork (leaf 452637237995) (leaf 4374793)))) (.fork (.fork (leaf 134702322327605) (.fork (leaf 4972590) (leaf 4407687))) (.fork (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176)) (.fork (leaf 4538781) (leaf 467671458581))))) (.fork (.fork (.fork (leaf 131404458745903) (.fork (leaf 26941189365801) (leaf 136905775325399))) (.fork (.fork (leaf 62129722662957) (leaf 48933703852041)) (.fork (leaf 460154348287) (leaf 138001528610971)))) (.fork (.fork (.fork (leaf 4292961) (leaf 679)) (.fork (leaf 34638307647519) (leaf 96216999387271))) (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 4571565)) (.fork (leaf 4465183) (leaf 122610110881991)))))) (.fork (.fork (.fork (.fork (leaf 945862961526514563876414799934) (.fork (leaf 118210990497927) (leaf 53689057392))) (.fork (.fork (leaf 455858856691) (leaf 43433863553039)) (.fork (leaf 1084492905179650891422031331382) (leaf 42951385169)))) (.fork (.fork (.fork (leaf 119310501748873) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 132504104607917))) (.fork (.fork (leaf 16476112489837125755) (leaf 4456895)) (.fork (leaf 127008962797667) (leaf 137997233135739))))) (.fork (.fork (.fork (leaf 58384687) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))) (.fork (.fork (leaf 42280214599) (leaf 92919001391241)) (.fork (leaf 53332555735117) (leaf 138004750229731)))) (.fork (.fork (.fork (leaf 4522393) (leaf 124801482776643)) (.fork (leaf 53331750363153) (leaf 4456951))) (.fork (.fork (leaf 127004935774343) (leaf 478275953455)) (.fork (leaf 140204578824415) (leaf 132506789388489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55974555) (.fork (leaf 101717107974297) (leaf 43891023967))) (.fork (.fork (leaf 95118293082253) (leaf 1238016210762704572061983604852)) (.fork (leaf 57809787) (leaf 39058595863)))) (.fork (.fork (.fork (leaf 4473305) (leaf 78624276406403)) (.fork (leaf 708149458509379421723259224078) (leaf 88521223397525))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (leaf 451026428647) (.fork (leaf 4473337) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 58384753) (leaf 4407723)) (.fork (leaf 841863304062557166928214507588) (leaf 139105067032699)))) (.fork (.fork (.fork (leaf 119311441764563) (leaf 65427989127267)) (.fork (leaf 50064736314) (leaf 4588003))) (.fork (.fork (leaf 4276489) (leaf 134702859460661)) (.fork (leaf 40266702889) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210183895384112) (.fork (leaf 4440477) (leaf 57072417))) (.fork (.fork (leaf 66526963769429) (leaf 136904835670185)) (.fork (leaf 56154801) (leaf 45099130993)))) (.fork (.fork (.fork (leaf 443375084243) (leaf 1143928535577249675704961974350)) (.fork (leaf 62127843434573) (leaf 57990033))) (.fork (.fork (leaf 4489645) (leaf 1257824460501553204927940493436)) (.fork (leaf 4522453) (leaf 53286355050))))) (.fork (.fork (.fork (leaf 118209782145159) (.fork (leaf 55630449) (leaf 1084509830141125496230477217846))) (.fork (.fork (leaf 66524279136309) (leaf 1138976170440675999679115264076)) (.fork (leaf 4489713) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 119311307448473)) (.fork (leaf 61029808201775) (leaf 4211019))) (.fork (.fork (leaf 127008827564131) (leaf 447939044063)) (.fork (leaf 4325753) (leaf 58384671)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (.fork (leaf 4292989) (leaf 114912724066501))) (.fork (.fork (leaf 4555237) (leaf 454113813233)) (.fork (leaf 42334217674757) (leaf 92919001325703)))) (.fork (.fork (leaf 130306155323469) (.fork (leaf 67627817787491) (leaf 128107668906181))) (.fork (.fork (leaf 4424089) (leaf 461630923525)) (.fork (leaf 673482905652448238364382052364) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 445120127705) (.fork (leaf 31338833174537) (leaf 53331750395921))) (.fork (.fork (leaf 58219437) (leaf 53332287348821)) (.fork (leaf 140204578889967) (leaf 457335431929)))) (.fork (.fork (.fork (leaf 4571575) (leaf 649)) (.fork (leaf 4374841) (leaf 139104664461493))) (.fork (.fork (leaf 577) (leaf 4563499)) (.fork (leaf 34636696870927) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 56875785) (.fork (leaf 1109271653573455062323789299776) (leaf 46734412161093))) (.fork (.fork (leaf 133606435217507) (leaf 990414902064898750246649167888)) (.fork (leaf 55040553) (leaf 137996964618331)))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 58384737)) (.fork (leaf 4342101) (leaf 138005018534011))) (.fork (.fork (leaf 97318389293101) (leaf 125908377215173)) (.fork (leaf 65427854876743) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 4440501) (.fork (leaf 121510330736797) (leaf 4260209))) (.fork (.fork (leaf 62125695688749) (leaf 86322064891931)) (.fork (leaf 128107668906183) (leaf 1010224360840251973481320742936)))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 4366867)) (.fork (leaf 69823216607263) (leaf 53331750412305))) (.fork (.fork (leaf 124806046703747) (leaf 58039191)) (.fork (leaf 4268551) (leaf 4555261))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441272983) (leaf 643))) (.fork (.fork (leaf 53762445) (leaf 4440525)) (.fork (leaf 69827109511223) (leaf 138005287166179)))) (.fork (.fork (.fork (leaf 57629541) (leaf 99509896421429)) (.fork (leaf 4465183) (leaf 18144022454287))) (.fork (.fork (leaf 4506057) (leaf 140203907735783)) (.fork (leaf 464584073995) (leaf 47380054034))))) (.fork (.fork (.fork (leaf 125909316690019) (.fork (leaf 54843921) (leaf 737863646672391243276268879882))) (.fork (.fork (leaf 137997098901595) (leaf 836910939368709853920291733522)) (.fork (leaf 1158785629363652716749034913876) (leaf 62129454243913)))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 118207768879239)) (.fork (leaf 633) (leaf 110512261243017))) (.fork (.fork (leaf 437468783299) (leaf 112713163448397)) (.fork (leaf 66528305913909) (leaf 1228113899115955198962762645616)))))) (.fork (.fork (.fork (.fork (leaf 57432909) (.fork (leaf 4276569) (leaf 99517815234611))) (.fork (.fork (leaf 119311441666201) (leaf 89619258433539)) (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 87421711769627)) (.fork (leaf 56515293) (leaf 4260113))) (.fork (.fork (leaf 54499815) (leaf 127005338427527)) (.fork (leaf 7129) (leaf 1262776220732490710621275799678))))) (.fork (.fork (.fork (leaf 136904835899561) (.fork (leaf 106115288703129) (leaf 871577492225609516479219892256))) (.fork (.fork (leaf 473711993635) (leaf 109410601984131)) (.fork (leaf 56924943) (leaf 4489665)))) (.fork (.fork (.fork (leaf 49259331630) (leaf 4407779)) (.fork (leaf 4456849) (leaf 140204577906811))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 4555257)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281874,3961659608259595000986059673640,127596536630518583343,8451416384296690532723298357,559878120757257931113495510918467669,147384471648,109803245665,8212023098997335974059544682,36775956587,38386765932,38923702381,40534511726,43219193967,44830003312,45366939761,49125494898,51273240691,52884050036,53420986485,53957922934,54494859383,55568732280,56105668729,56642605178,57179541627,57716478076,58253414525,59327287422,59864223871,62548906112,64159715457,64696651906,66307461251,66844397700,1901354979463,1907260625032,127989809984170758282,15624128417435797,15575371702440086,1038482444534174224814233,303476245283290184458277049,1761687081150,122688147648,146312696001,150605435075,148996395204,145238757573,146312433862,147384996039,149531693256,281811264703101614960239757234191732938,117857095885,133426352334,37971087502987729356439623719227602,114098213075,103009051139467647226075,281815159004974887521045105129060307165,244597424051107799771622916636940865759,252573684006177816238196290913606439136,8153984033592630577723019491,4482700129461215894136961126892461297893,281815158975264327168581929053797486822,265865153430275555696232120871325012199,148461097192,146850484457,150606221547,313717929374222723495298551660548100333,3644632100508856551023087980790,15324652449206525,1797660381440,15320253865824513,1031704150026294503215369,145237709069,311057201673539447808240220712296157455,150605697296,148997968145,126769088193474859283,133427400981,1846523040022,1852427899160,1834710438169,15223485031092514,145239019813,281811021314183953288591506789509632294,337644682622688423273093138116352282922,121467801659600867627,15421421283807533,148459786547,90882677945258400215863650326554063069792228908060639396839875500151092,123125328636371276085,15131114779873590,126764729727234609465,4721985020816235739213540194724495855935,3268289863133344097525284802880,70581075010332554258768285503813,1051739546661867618931017,147386044754,3693336544184602964,4615343940339763719919879950678,148995608919,123954087878666981724,133428318557,15025548778312030,148458738030,114098475375,1393964740100260887103775631151765384991094,311059716959742275538589418610991174008,122296565148254540154,135573836156,84776730019711454914702035512877163176652828840317,302758885973136479695930529581012920197516988801,127161046494980149635,1051739115552189626388868,8398524109233535368553402757,8345329897430965788102201734,8015285767888661174575796615,126372767029025149320,8371927150906203168004215177,8068479389395420396321345930,8121673306050084797419721099,8148270264377416997968908684,27585295333006009325259093646643597,38682441475266792854423040603865357403099543,1051738754028333201691047,128386126751916298666,8451413137669663191098036653,90989004122520579011121121537226811674958311461296,1041729071504341245628851,121503834854666342837,126764681347112178102,123918058929422537144,4971874301383395579727426818489,244591987919667144500475095206665294267,121936281575574475196,150607008189,3367337155829698736964179202494,90989004122520579011160741663113041916900956967359,285804384960600707011213509683399037385,20402606538,1870148243915,41945271053836209382297112546185677,3268289863133308068728265839054,70581075010332608579074835452370,225985960004830868458990729612585734611,15623750214062550,271179793743935201531046476141237637598,145237971424,120674974606304743906,69235813991036703948119510979047,303082726124846467286565897874597745128,170730656233,140939792874,4736615763168766612058005986942802563564,4692738435204877347167925724912848835053,303082563865569638664074849975632400879,32846395731104607203228549444889977445225223250254638645306815716262216177640681509375]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 6912563784225327993723872593298569298100981517563033077524042315018279816011202296357686125136739359210293265279558171403851592002141568947230600993093818146890658449522766955849906157014516440970001909674660066065247060332081544525790406578942153800859079904926049458735270256408302698554985452431330530273653472856163324977436364977158459820049665074213299129558382988531377443004060483160357112847472242008371244205705608499865117427011281309288739560341924643289212337167517011274719949223949676578931724126103983223156636121040113267997007380989297985253198220805491710456722345634770383236676200242653137714824688640741329625045757530372669760444502141528669150407048720938957124674283298701460942102736082601525196642751537340478717910863438000327155056210569392561464449464470977839321283512117080264314261702084598764894461600008723967396197396681157856580618852382873602385119163757941040315509898767665851203240636143877506755266216657676794756733195388238958279238245443288325612341868334625019297045271502433072707468133291434791797395252665773906834618510203954209182190282260501770432522412990486042219541437363880232774472201280324846889585888097619498820414470209950067382669410016447961705625105168646576963848922234420193722931595031000891165446330387189910571530124338920565096656702176240267827340406174941822833395412946488326423642741790847875824787698534045544074959577105544556184251606571745764410214664539025926077985183330547190407905083765058032238694647321294676399163761568897416333946384353953762485557002326318364191306523930597927686968559504547984656408518517982508369354350149902669163246047190830426331614600260261867262694802862452596702004056433434789752784351320911715980030581788094921131025533758121430650229498021245989621965227285369222845224866837045999050858199527500346516068040881670273537634483389238311707190084760493903789740530502934273030470108586711103803453773909995093520615010134779153306926673896141507559886415329902134344235965702346955726926959845233597520450988229138749721349085870140391898763124869539338170416598359045331197972865634595696543580709299256820342538462888956567195504536745847331038227596546839868293369421392272027587117847508277311244405966055680442684193155724124211674993264666620229935641469825133837096002143063334246204977650345357118431755800877706680158667377922036627970979014975490960666372370580886764634449581980991608767750195517752926168386053237991615318206852560604996325478211316725515269580511373344753187942736649944728129872351944201458461575202964226816218002629147624837898024559874415797179899463936334697152034318367649317281260396910487640163136052081617843232478196240538257790363688022425328092402271088182264302240511554346696602080938898485063271174823759387208642226233927277496556764212194904282609146348920823689245150409853516355995126624370005825752373684497993515909659043160318104652310238892473306368192223989598886027095285922540551520869966285686396736849667338604746932452361645231094496708563725038145628727912464190446178652829980382412511689299643838567453783409830436495478455913701081888542567075512283001948205020150893735717194260526410093389630436072906401750979776001133626146462719181360718081225261243547069848838861042148687254443682888628902602630655864740918968432621724508496642659193235710097058372455546945539563887606720439099830337351575365106550565359592437625553873666812484612158200589961011518215855423226759019200497195028339782508924448405057572856249735516345887018377654018813067885212731042565930)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [46935259005056291691348917409258768979621345560441043971487004086464418306,120540926467,133427139076,766340951912568504404834220653343413947835292019855881,135576195595,69235815202176403069772645077517,69235818830280045900932190638608,147387617820,43893531317140859200334999466349086,297767842154857184562459473043582358047,121900248380509000227,4446932103659464068746516369957,9278111914186368618124499584624895065051238956,46710264365,148457951791,1038482426519775446143544,297762730957926503398663511738679300665,36997412994932236559293698757726783,142011306562,1038482372476579113144921,1845986103898,42269611266746657269405941041074780,271180036934751020713509114522490376804,244597423456874819511891398246761239141,133425566310,11169770107251326285539671835150819650293544175906856366307442528879,8451637450077511537241461366,8207659807780135383183833690955486638293357182,233962301564917945434110957298710516352,4991683760158820886944415486593,128386078372599272070,11419359164859529434992665912137157039306674860,283144549279841255679351079270186554029,9833197860365142662722582444608522269206364668666198790838,124314375698778886841,147385455290,120541909691,281811264752620426343080500554430124734,3961699507091521129016755229377,4337971620718603565688125330114,123918058931033346759,4912455596463784758257938600648,297767842154853557047076794422966358730,38682441475266792854423040459743572257477323,29857420400348812579478538015904460,27585869709377320450984302746440399,249909548939914125583305533325630411472,37970849813664483375029323816407762,37971156855437289494456716139041491,34400759437766595860423767918645972,244591987919674399236038446894653280981,297767842154857184562459473043582358230,3961659608259324778411347677912,2614616411533125878225601499865,4912437462133768681051288769242,4516285764802221305012859179739,3307908780684086572792720855773,3307908780684068547398021354206,2693854246634682870958395888353,236621000826574076888484617188686303970,3644650234838908665829292249827,3248480404358026903089244672740,3644650234838872628229737812709,3644650234838908665822849798886,3307908780684086572791647113959,332327446071478709594743429250420478696,3367337155829698736967937299177,4674761435005335321266385851114,4991683760158784831759117456107,4991683760158820886948710453996,288462110706147077643479683010251002605,4516285765982939033117443494638,4516266421989107470946063880943,4516285765982939033116906623728,4516285765982812925730270483185,4654951975344502349295367426802,4635142517454610866992379990771,4635142516864261006841076126452,4991675297235325671585865274101,273838817444890227954842297307277169398,4635142517454556817199781778167,4338039321449963725853593113336,4338039320564501984921908876025,3406956072347351475513652417274,3961620920271913868842934473468,3961659608259595000986596676349,3961659605898141536976525071102,4833217762395335503445597885183,4575714142308998702819847901952,4575694797429831507103957062401,4575714140242945341170752361218,4912455596463820795857493037827,4912455596463820787054957564676,4912455596463820795857494086405,4912455596463820795851050586886,3367337155829644687171580990215,27585315112239720600590357585597192,29856974738307892383682901658997513,11107018054345552226680508951688139331301643020,27585275498158020602459598824805133,36997383284371293782235699459920654,1834173502224,1881960846097,1894310384402,44461379309302662587322272380752659,44785977091124784314196519618745108,45434994447018386152554990564086549,44786076203709068153779755927016214,45435113311025921607346067968168727,44461557650050641426996599906439960,372204610532911740553959383720701825817,4736716539004507844794726368940751524634,578212002633638396551788109022761755,42513000181990477314493308056507164,43486734183713736334517103643923229,38803245693227757678421519636638503999542046,2874872264247390952104575085562689161171743,2853094192764450890442919110687055995638560,2918428407213271075427887035313955492238113,4736724327786593931330864671223300690722,350936555694264008684753275828303762211,146312368932,146312631077,44217990394058842542234905365320487,44218069622222537542325996582736681,44218049870799285927118155486925611,44218168734806821381909232891007789,4331965884616519511943952929877265584944,139865789233,139866051378,2836760639152245844196677129530331121488692,42269789607494636109080268566762294,138791064375,138791981880,138792112953,343625801717446971383782336996761867067,145238233916,145238627133,145239282494,145239806783,145240068928,43893095480028267547037878207058754,43893650181148394655126076870431556,150606680901,45516064608692549449367529447625543,45516143836856244449458620665041737,142551323466,2891205817859595998350817066719414035321676,144158528333,144158790478,43567685481380364176538565123380048,356912402521302773063167725355582362450,147386569555,147387093844,44542568424457712653901311507501910,148461032279,44867027501375695995801217406473049,44867086978116139380684467528078171,148996068188,148998230877,45029286778204909359192795416761183,45029346254945352744076045538366305,368881540543449450871699866070000964451,140937302884,140939924325,140940972902,142014452583,547221897164575450549104420306555752,125539552712201343850,126332283006326477675,69235813992955435547764557419374,304718471400653555709230919671772389061959979888,124314472455802131313,558093268712135992523297119877665651,127989809983096886132,8615846824533484254498001781,123125280256248845175,20317609429279793727313143730333442799907540036141290362,36843219267795729181776880734129774940722046,554523564621892117937061686239761280,554523564621893003380777224298435458,306681002312338699365871049618577502850099811204,37202557447264359055945085551459665806037895,308643500556916618612418686195976587650432865161,124710789224084607882,125539504332078912396,4586521565243464228630873813984763253647,125503519518209741712,125539552713275216785,4601143073207005451210001295472451392404,4586521565253371375722615702271308927895,127125013299914675097,127989761602974454682,119053577583770801052,66314175143901789397270967456671,66314182397456707098240155227041,120674974607915553699,4451598676104722037035680516110096110502,4480842665706300445919923415261466694568,36472992052585609469737219363277668569781164,3049092192575986951805936803254530428998574,2967424424514961720574726897470906058249137,2989202495997901782236382872346539223782324,3010980567480841843898038847222172389315511,3021869603222311874728866834659988972082106,27422946905149826026989548906582973,304413576891686011279253352534727824320,3961699507091521096030601089986,34401264526975211570229864595395524,34401264526975211570229864594412486,281815159004980933183323050757121479624,34401264526975211516177872167637962,34401264523347696187571036261454795,34400789154372610601545474997752781,38782453216613175334817897112245199,40080557174451183692190109838808017,297767842154864438560189090580207244242,36186334530543126292360011998663636,36186334530542978556260243550868438,297767842154864438117377160818630595543,297767842154864438560189097180766671832,40080557174451331428278888807470042,26773998937976215624573411356120027,26773998937976510772478590708945884,40729594281769217737377141439009757,40729564567581497429406656335909855,1393964742615279677956582763721224544424929,34401254644007079032566122948039652,220661827365028850651958753277446886374,3005520094411442905564027346306787143685096,2983742022928502843902371371431153978151914,3016409130152912936394855333744603726451692,2983762629694529639861422054052716298441710,366887292624202845604939561667837629424,3005544026357473576047363135114132470993906,3049100169323353699370675084865398802060276,2983765954874533514385707160238499305460726,348271771372936963457483504523099313144,38803229741518084215638617454737763683701754,2967408469316297797656129390274429104002045,362233615029043750117127599356867056639]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 139351444362524258884660448640726761412531151948721100082210928798598514525609234681283235856690879331680298715258973573114486831190394242786721968761999816047039612358415112000110441272198488914745874976583181068626616603150573531823358723393117528657986137723420528242971008793103501253551990707121016193703457818422426297855268570558386655704034399229877313192643304872819308516523623718457385782016609541277326307299172904992593530232607898787935520918492406298734181848619058275403301027431350046624515085512948740194857885888885129824756864408885073760751966733386143268481939975187588292832182108276814440499183267486668135393442571682904753627687294598921215018897451999681468751489272440632175993613527615491982138656210667473667266413750657274224306497717359981294068318868282844378153384340363129006228295733126473046768489539344386144459914589785016334960758993559172843957276593321090200587915477008230132887517766338828641024402006320963527702499367346597366081781063940957555395025105945378351448382369357852703209069888387666628216186015537642992565860298811609811864511983499454095336602728774626681663369049482148631772171915767282715340533825061569472838225429376115939288769656752486266509641866022347196518810736172647705260603217140786806308522461633570567972823845051737373424101962776870114658555153685388938014324288918605135762946423417236113908782767779053047593117293002354112975564120126796587059980564763332995121242429305277216479186175861545172765177407398371680662318661979809190742249420151320621067434348053401724516281381447953026854382177522834601793216645137596228024312949795103593651300010670914547909501315859327279169876210555417888941111383286301257549226398858193127114063014996875083617493992491352248021444373382659238642445313287026793767961445057627919116689402923503030206409080431254044539259918885800298320706895412605093462395263691520476289193173650658984473121256762976990641798785501156340557808931936927716592095323365080009721320114383476361578960461966056921448183338567561337003999045911107467135217829711932149354364726312070570076735529643428189457424131583527248245131525677561647695766676846044719241563516074188157490743825065915071743412763542882777911084559542871855489366161548144139856705542368187102978871877601117710693192073728481539653525340003302786831540939415852924765769863651966748572928313718016494309809369900149647587980563848741688774454213989013663955184739875101988967164709505299043972222754879390687922233521492784286060435429148710861733077990243981689125313735126354183879823880047239334625196454715765491631403457469689235486840998137728553584182614231967478505040575640822801229332977133931441366533590239443967819367868169537231968125790816808609440836183927256960913244089731386296812313759469390678950905498802948706139374167247152790830316530905764632453539502682520016311009382894866351395735145657633649194075294245126035433422690291556905159975121722504697332525959097354566480110389592735363528981172562789742101384302754218082760617415086173859687543268941439461300338524394734344473449533855970711357544490929992564721301989121956832774403683707181419710044399505924194204908079885099035892662390745265008441339482949155860662839258231597141618399463927354683754248876649380533013556602409707620895218010734262835597711399421093514222065174049066641103466767652681363037184131801744626625019584639720794902149577383051892089429886367297000414717494108599321686142491422907819133440451089575519160051134892408145942220961440336568300102723590007686415491755874476894264129934763495014599421726172147809356515079031050911648009580549510287850183286623011121834483622009229496384843838185696515157347499710134844041805530961441587760006680009266257740821857716290107124459895690319273782358715029897222321441188765565755631993824185268905612596866476177533066723552524861473097780841)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2967429076082324593615180072895991424291840,2967432401262328468139465179081774431310854,2836744687442572381413774947629590805648393,343619473387689757902320179812118107148,3054520755248058044302753289776961766134802,356911753345538916631358250414921552917,3021874921351398066279448450301434391073819,3021877579969678622293605116270857345143838,2880300830408452504737086897380857136714785,11419370053895838624311003396709908043408610341,90989004122527890414204376580424069034048866063403,84776730019711454914702050021020106358311085151277,699389860109333570172621569175403847986777805692569076581723280431,34400878286055439148925267734697011,199138920914074981077034114235669564068797784888372,8207632574555172661975951406373918421694551100,659893331653958006471979160826178525357322985371863069931754394686,528804409456555926211287964400587839,69909253375505328485190044750914,8533844406189608695457748036,69691375927705657841269740213318,362234264541587750314951799998160933960,271180036964486970131713954655714939977,1051738321682768973370450,4269898485917488212,4601143073207005451210001302069521159258,8615847119681389467405227099,4269898485921682524,29856974733472189069246165476152414,37676168022460406878449888427387776514757727,281816538684202956582497904731472630880,281816538684202956434923952141796217953,1051739150345117590459491,2967408471263488363485682428203099401065572,233962301564954213651421278132505646181,1017796322570415821774348220733730021187127873902842982,985574056089770304439594369315493324264557,5394935110573593478519119002736637102734289342815338763375,2529137504554099244029602624450007126032148053726325,40242836246231324307301269463536759,40242687687381390667784776989447289,559878120758468183801602772959040639,1393962083591657975272665940582864705295489,36472992052585668895694808339989382037312642,559878120776602071095822210579633283,3644632099475280368362979759236,2439314167962716772951626198374783740023941,8425041082045989695397926022,565394975812547989158280073147683977,3010980567156293577258751758876491555902603,281815159004983351772886099363722728588,8424816769656296485252338829,8478009210553350222332925072,658560318515705160008296009703722559315198462221194386,2945651004599384541626406700688271872791699,112692685562221422453917425194896618833640752834509375247127704,22068053988433535958433386604139673,22068053987224314990913578076607642,766340221607835545585900110838484698430331395510211740,244587119903628209580067151134613476510,29856974723799453842295492120581279,1041729107541934894617760,1048517509358860717888673,69909257002875335211928843457699,38803245693227757678420338630653635521320101,29856826167367962137818616701555878,29856974723800044138110248872809639,4446978044907077190044716045480,372869223916712185379254196086606140585,27585225986601521151303505958016170,329669314529093158654852810641228862635,297767842154853557047076814216054707372,297767842154857184562441458645072876717,13756446302973850463474716114629110561622202650696199541936,225978901399467791160198382917081765041,317876188718921790901635134230184412847604667572,38803245693227757678422257506401452381607093,38803245693227757678422257308210083428471992,22068054025910384210657657361929401,2967432401262328474184094277154920304841916,2967432401262328474184832146917868686906557,74910032724984567515422305763830335454836805178561,11419293827322253826093745420911149172354454723,4209305654149688762115236041924,6277760300089924404782685617646218941519150269384574735559,29856974740725743986883362989511881,11419293827320306645432646288603562035399103695,297767842630237040423233960028995065040,297762730888598233683335595109912679633,4736714105253993813023297030399788979410,123917962174010102995,2009193922800523501053750084256270831228116,23238743155935197955665223674300670464323130582,11419114134967865321017102849302295969125111001,281815159004980933183323050761953776858,24665990914442893041162545829457291687306368219,111085747517962432178375463102555456231118549840726582411826396,64551319513739737081937863480541,120309333018770789116161411038318925024,40242836246230734011486512979809505,313862054662939795986257278021062068255519806699,40242836246230733993472114470327534,362234994718233369408034506071582577904,4480842665567651161519960793686439204081,34400759437766595860423767918613746,4199311454657918706149969073397,8151539913789796376506340599,40242836246226749388602029670438138,366887292782708737477606301156369896700,2967429076082324603288062675563905038324989,1393924860095955068995636148660063677977861,70525617059532784101078759544995407638872422356235,2221506862812869276928591581545175930639633,3021869602897763608088399082635996689437978,4446893415671782936603391169826,32453885830527166342785341260567843,9144400007775491243421273071796042681582359849,8609122225337674333951574607970674652257195307,362231911494812392124038972763471189312,4635142517454592852593870509378,40323728131241499334022461970912581,34400957517845468795921689612588359,6106192650954706691718751085419825911500346727732819891532,3971572804703540149990449222998,359574915797112685091926811352596944215,34400957528725801172453352184943960,8615833542823565050775147866,8369199392273023774923527516,1631436289504751168270377260731622077106806908810007903,281812644075321763204773898692937880928,128285187791122649653810645145770759521,305741019896759596738906630199072658787,658573107011887293368511523666604914882548658544055653,281811264752620426343080500552014206310,271180037251692689122361962511932855655,2521395088601176248318687021396449200154801662072175,6101535240999477123354075722644039354787181838289545839909660454893032099812729,329668097495413062167505083074109412731,2571094207769148073102869307113432574164809212794241,173086936721102476723399191274286866193139825902307137590661,93546855044315597540702737833491699019317717767558,173086936721102476723399191274286866193139825959482280023433,420225462062685458881833349730565333355669339625737409042117246431613429208139744515468,281815159094112616011870430549858424207,70580937397474190655024633320856,6106099851810110820508804674604603281848791119935264527771,27941653058685646477376585685537391329108813039924769009430517224481592736,2221485593785732865226311513789399848195489,412092670564343282349470389725902405660353606642027329394726088452435593233682036528547,68470282214803651441343635545912744591053208130216628677654626318424067438851915804295358527269511882336919028450633815472,2221485593217756065636497792787388205634993,5395006947398554677759440548431757324078984678694575674809,173087194133193652385555768064888799612925465190351770359229,70580937397621764607614309733827,265863530837507261644136817027384251844,297767842154853557047076794422966359498,271177359656683338692977124710313366987,766322681000930857312115546702760507570898638725813711,22068044119972218018168023154038225,24442983462457586809747188646730808072246564306,302790409756199321482582093226342298154254308822,85374812417503805733884641100555489375874628401213484415981019,302790409756199321482582093226342298154254308831,4480842665627072283405659060075736700384,10883923475451589069374471280060589854799271396,3262538640393583822119065928824977484735790309027200380576683167684078,11010172394684004367882069161307146217317090865445507012084,3262538640393436669619511315891751888160005754785531670488820320572917,13560244974684843428190358614485260698858672764759021032953,22068222383337875112896821497042426,3049090863185741794790090728813299284121083,1676255429109109260498482363024176711849967727086376446,749588318424667192492678405957211624016858169122025457893200281211783714303]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3172447618466831176968882934998007608906593625548704137977813489911328179485839435091657707037918424488221940794368896057332204071323529937306776303375282935982350934360705494819676215534902900796956635745597194599000845488605171969475249890523384104775376369788438673410637764983715817686667754870322981175460440075283143154442552001700203783991232688255537906748339205241185614349410422650483886608363295847403515374059658364175596085682059549481324074383010908815295764343156078122075898520707597786011001811212543769408281515385252699016684385412161469423804308017504466147870625629970384342336795707486292093835021166299972621828518634206572694360917066844068292340962129583466254238682879272918879612714398958840273007579537998188651040991184357366759199859583290836843502449144064299465272469474654396592190753811120564666128683322714134497333768611050546438908489367259295168614653113870347050701236040360158159347150741659520205914774130623750644658188654597415692864625575598306821146107219440700519025451052328136094589437341479309989974711116965356800980668028046590759492650385137753729134297571816664635155384949665876818534348212550621830757673809198746750032803765008920566983423159588941657732669791488882150652557095171297654291937372955432228642759601476540096622326737583101796204781699114511185397695341474059602882550175179202688557829256999043416776798804591142766777362835325193414422596954448851985302651509872844407675757446841448223961564050797649701787279147707387472022952652750303238979303903702138100830492768001863049536601721120770034790369161400015524010456820030573457263449279049096827169524896855979118105083747399214954739856156857098273802274727275448780794282439129017183789884946726503226755733947588648979111260979403334699845958395959822384460690763661311072075015106771376085043741641499928376636413573770145497013179773672455374605072188355412236584263330757607813968212838212005623523951234324929622842428848274918474525125581442201000015895035991517103694188767238809305489713035798182142786568478477692371298582447021686361906313746106760256939537196234298230459954668828461739490533740281831099256895587692180247321554795977678526739712128863936890147931415378931465760164351812692387584633076344932813716460976720184427460893481929863752877108452045948488716456780974179890627994930209538507158310312866411094341844106190302875409205708315190641077233625490212797948403262735416342229415238566898184468742589876006456835733606694829757014279683044438905724527597567789141652318939367420463576097382615617869159230501294882276417165819749136629721929855633570758886214829694192541530539351804926043487722155488843782834613500614086541194301557572588342153037409138373334581783232232931817686433817984874515883788542617846225471939196156532659254763085503219813496787922050049725684160887782332415790155217162267506067392248931363360755361537866824837881803216542047893611045210312537681799695520057188224814439420182496360710046539755836603412639684372024037896104908195150506363971650238942714855622164528318247895162479504684220574189404917181400495473505457036068711051319321154544852775049586259722844640939073495039439133481716096987419920336859063848315168248654921919068244145212992754532868438150953001593128708101901512070100001374915238314504571368910622422690094510148050442286001619121116861710989004825561403525120164065993692327390764343145247860462641383932141044373871150308512650035956623114514100775398956027994378691490428083828205931833096916703417527614854399316)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [233962301257902770029094813657891575328,1860304876242477933442474120970384705082980071804731204418248390988079830870169121,285799435468286850366381116358019978790,8609084113712498059213714584034211316054890025,34400957516636542976307060436866603,32453915545923812704590622852650540,46935259019867238655368986547285178687449297208255998694060967028088706610,29856974723800339592255804840253015,24309146319506475017446964848461298367667738204,285804384960600707011213509676953441886,1200343727941772671467634082155428746525711697241708159,15239602722981152996684781457397078656179239579190896094042011274065764521253556098715,126446507676,637617001167834145900159624583708732914246935519172257,27585225986602111447105068570646178,48615614181659172022633423147729233161625283216920149221185187,2967430406040942752696154964602677319800485,2221526136619016140598567471888444362069670,3410846320640411321415624369355987258137824787209221358820349718206124,1393966067786595442717779184252429925357235,364887933359519907732695522460077659853,90989004122527889765097938574527782651182913263310,14686197878267918539238226717284058,4480842665567651161519960793686439204571,1393956763515222733755272751283183112263392,297767842154853556899502841833289946849,13364845814587690340936718302864637510997961252926511748839,32453885830526723620927572768200425,8631829106262572350326595003270679236843475187073389303533,2967419105087613117273942953059006972073710,38803245693227777485462886108519046370006768,9144291104124092714281322361418524771614562033,4736724327786591513478630894235364529906,4516285765982884989921915049718,37212286064288032692953225855205247503406841,367550121552175152984178522314863154939,6277859095411165738428906736566172373154893040637814347523,13364112482025311956200976053847663571775961748037631317773,13364112482025311994312601148992771479673917780395671000852,129097023540135711167787596671814697929638867107198935514185452731859123127020940438446055659764737237156206364,4601143073355558255924246935057416066860,10873532886597478226452351686141013654848954521014883009469366769457,2497266305552110165917420495691206671010538245429047,1400966981459685726234782632186998931136631591185061688,297767842768886324823196555219233150777,3644650234838350151290476468027,244591987919657471765626490882205587261,2047259024915835941527102356384795412043582,2472506591164687157612164326887615296999139970193217,32453915510862602248077800548439875,29856974740725743986936139547645764,29856974723800339790471362243761990,27585275504202649700521749582059336,3367343201196612512266693285706,34401264523347696187571032771794763,32454242362094036470997618780247884,317876188718921790901635134230508689612961388368,11107018054345552216776988637405097132108650324,2439314162932590058354257566241443509442389,38803245693227757678422257596473444929017686,40242836246231619887547615265855319,90989004122527888791344183013264885447252287526745,218001829662727834747757170540064905050,1785882288252054406883970969004665204741980,367550365178822037176870511019734177629,24309140885626566414948164072607541318466508638,1060869564797341404900836674067013461878365680377644137869974970946198114803978286855607413974731370129963912107871,8424813521750158885031614304,2967431071953203042390838193902156728080225,2945653000470262980729182219026523562547042,2983764625565408088637080175058881602230115,3005542697048348150298736149934514767763300,130748342543648562656147387716387734555272771618090965117040843807728700939690482037470567307715026202157750117,1057562816840795300903287089633752982218263939943439885199612342097863949610497848574091916047149010265890816628582,307796251955655624590785868737170799366794745703,37572784662474458887204366086505833429833579,312487688095434541641109284368315442820513579184715114801759573614258480618467705320609121167703785024564804247558546342674285985875990380,38312214258677607993025849657743033727031149,6242850098655195998223408347824985581975899037335076956621617764615643187255154,29856974723800044570451415052883829,34401264547526950503678560564975478,28272963882778205114601128186436469010245908616942985019945319237927409527,27585315107403574456169878897956728,4199373111055454801342875604858,34401353679209779051058353301919611,231021390941082729021579376449616990917807520519578846445622092740080169152884866637460379915097980,232489882028278354703225953872608557996596879878699045224960683845457945214359057015601166349866877,29856974738309073029397391865190270,300704163040346180023261195068537083496918783871,2521466940747445184735869475533181681845990113253261,2967430403525418814597585341019595368929167,547040583436076213825591838753265552,4199325962653197797241613719441,4199335635830786269336103491474,36348613544293647046421249882331027,34400789154372463027592879684163476,4912455596463226243725028267925,2693853041988778158984962545558,34400957528725801154438953674446743,136262178536884356192017247419265718168,2047259024915835941528430521958102499760025,29856974733472189069246165207652250,29856974740725743986883362721011611,32453885830527166577005508574844829,1050918240397635589228058185174552110176158,658570184008612631562431707572236001384404617853147039,22068044119972218252357406558820256,9813313462074177831624325170201833363219519393,40242687682545539815369272567699362,20771574463036098655009667813742499,1393962083348150193603015755314243566999460,10348721926234308461267340090456555951942277029,11419293808046257238404333462596076967984895910,20652850137244423377534848086632346714016516336043268007,126764632968600557480,69017936546041208619382311557033,4536115777825355249546074101675,362234994638950804198923845641690585005,26773998929513734887185240662579119,26773998929514030035090420015404977,2967429076082324593615475382930757362554803,3010985219048204716938787332682023693621172,2945651004599344926335928168654102345717685,3005540701177430095905482099562093550933943,2853042352466709516532161507988537532848057,2814930727371564408624263551956179493164987,2923821084786264716932543426334345320830909,4199373110760162767775937894335,4912455596463262281318677256129,80553385211664795711911521978771629424676099982355438952159171,1339479681550923615211037370300354762119109,1017796328190263517451947144930920323470850181652649927,398259111376169900161018790139767759367161902957403898228957616072,528804409456555926625603736955885513,1037271408925626921157256596389078191236732535396835979200870904902483936884904289010092200671907011019726764742609,1418091169582039409928548639903269593411019219286009037665966035,199140794345482287699634967885259408577796373583830,40242836260739172444787536024737752,32453915541088109462127916481746905,8533844848983805534306932699,93025709043655674522577036281909196762384581065792955616323770612815838,50970982952371603118267582797437916111377946690073249843052718270763170919702697959,8774372738023875192832267738593447610348724606654647991174714442295502729312008256375461979217731183488665560635512810,570896698239230686653231712162650091,1060993964173473890747580846933576777541882214777300875239909500303337385997528496824622035805870077265884821428208,130748342543648829744168397032325052573493154652319148184054118468362084904435268458698759904079032179090364405,130748342543648562656147387716387734555272771618090965215132533967561877293136452768609632282377390733165434874,281815889647099267244372945255337662459,4824322738162264027737986226965608460657661957759949469888411572968883963482343284526195682351364904548949367389750864978951378943]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1907438350219980663310830244288741323474290833210710056937684879710121392110706559360343996957469772176112569433940092594291932077445744934863428526243012196177185545391793937474655963480030886260531029672359486861881713084757043575839945187510692786464430936410825332181874433567687974296434329786334350475162812901300448531792469622520776080411897894929324727850808415668290607365205257017902238024895538321831343258129813625085881850117264174909183300036487375778175093299473039147261306659368341269283313619047652559433952710352665404452600816676321270141250695268379975162230231797946919359002053681266798397261876612238287201209277183316086463898804512867234821502249170949191572094789591428998066347968471461196813298721081646805987217872678564820741952279242402183385274958288024114324823406849151278497954193094386277462380997848795856675160668429265340087594079010859248245473920316183264466558067563555193028350174077209539461558697475228247846462504898783788471448259036805702876282502401228471856895455271068139666190213494915606270977253425438101145042382369140803163522665187446754505745385724132725930720042006342741471714772219864426162787362300512149781639350116801883186254227287086519358231303498806738249427937592337305255365738299354353274869483781570407400031341559063760687622489177732100995336950897270980650379669463344981505034368367815925041163649280392860646647133671052961597728912728734299635722344360936177872508111731477141844567002894026035629135447888023191412289581485964837972752636490797105146927321292516268329569421799163450107681327189020222418290597738381706426241697551662355793057366716208555603554314529036615745884764854083889945033375805583359488900234800333561108325673998355378157720347120638857675156029552406116759352259058493042766353102076892134145281805878138813520513793235538371182045222056989550118672303252418667334046650402162910104128985130368070010757940201394347054975612598110323116324825094788055629107039980907042925313342392709540061248695859377745020126314010045882132396056671464861131513821348361528163930818860914468051330664008486273060216914480217642217590001554858005820039506208524470746878240390573903399663276027187665420266435189892366618479184713872997119146283687688649756855172845564533841814235135466807623174211447736519570101224944264326679584961772449055605710916958893114499147384967591074581531266425013812359333023867527694542551615785458437976267483374257883859723757310497540399628570170544612667169180292581221359637117801097803371604335886816176540541879391239235408053459835308836741325775400999481077779900647350252134572545266309306352337519300529098269826000037141511304357569139291172264071675936698574408772094954913518644404427825877915054348351333334449809484903231900684275408890677566961441674973020908824543237304162127025943723289872809206827733373339637054441504775253760584926043048579092860202965162446599213034411094178182957328223936098238143553148410371907408741553483628924028307345552524702908875626292949797915205774326166486061082592361774432741435124654482865720552025594823159616772214148717253902430728114458729870921387215028581564762247022844905551047073757392936115897775494993428388407450224820324202288635446277784696956937405204241695714807744869531920217225661854091187190160897302588113729458322699209262084471572657932834721623987675350295613646469991753795244644965977217837621849827152661024374440423591531368974960955511749)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8774372737987174739315565688920965250425155184221444360131659868520395561929298435736872186234545455645643274306295810,64987074407568190938702355208195,2221506862813077259319000716537446445881349,93546855033423903343151994606576244304616416712710,36467540884518284806429687128968093669365768,12848960475441717924639210811975569468245895325683843962889,69691375926674459633988532279310,8581056645086094164149018598070028738927632491919122517178435556937585570006824414175457632878024569457697996868261905,8774372738042225428067417006164884742207631586238357755775050645289457661152506104037346406222213536196486033087502355,1071090422119815332507854878723213017967078602432650814563827207140577082340757714012356638042538982796145507538965,8663554595559781666805415455377621810361600598000888512272094789451271251163202338615904556151871127420987463017011222,570245987636662149314018301001977189468350428385317054767385527650357329962514533102758404698722976233377807550979150515902489,313898260708782545712209878884870376852080662561,38483127532111263601981543096097109334470209450327859462115087637074966926823219584348815732916296185024375527458,129500679296550464465434164314820979233198935592974137923548002898632311817518988278391177068747282567082907683,69691375927707477293315879180328,38483127565710989117200770957628508971382582233568996193182497947854321148141574277490036304241030295073272731692,130763225648828166952895913916532842533096328728022654000652375831896582690827436807611870947174023484535838765,581401307109997444004516400987438005477167330991646590006546886625814782472712219813432041281906998014927443785654507883567162,581401307109996391839077884898705279728682208648027406078629374183804444730265371765096766449529730316398654820397242497734715,8774372737987138899571067475417303052771762173012782198248419973955466179511764365738934534710015473870061237849659454,3049084216640055236460821452539610069571656,11419370053895838861995490939502920824040462412,8774372737987174737128114625711816538644339917318509459405672769609241155373867041858150649550461003623352509015365712,2967427747260402916223941404964564476467282,11419293827322253657708513373811359311058049111,40242687682545539761260105803798616,2967430405716394486055687212578685037156442,24309140885626566414948165253199162035877812315,281815159173340778526134768151724005468,1318096325729566054169948859320747598072838818264014082359269638,1318096325729566054259238953730192214886096858634772890458888457,8774372737987156819170177203288079029531156933884412807098542187256921843489153164981274785147964722775754066159048973,1631361387635002802742304345586505555779840617553238294,16771145932110041086798480004486957694621227399,70525617059532784101078764381436555860337503246767,8774372737987125460282395305312991625769469237770120023139658621053124911349800266597325497899811279614937391075269081,2967432401262328468137103725624361966475738,89161948669902673846062434583161526142198214662622,2480176842891590819779808888967119020128072613599711,8207183557138646914501286368,2480176842891590819779808888967119020128072613599713,2472506591164683164654126553410762443638145026202082,15606611363896135953358186715224969815042380885162097921488486469972363199327911011244646106723471067290083,3021868273832037004734225569171607451179492,2967423095124686850580085631982524537346533,2945645023641746788918429657106891371813350,3049090863185712081811295537766148908095975,8262797686615782008771680744,15606611363896131877794264337023437351684857321965313298248869184070487871807416686969851805992802641353193,38483127532111263601981543096097109334470209450327859462041527851113404261622018927045600892102596707159562623466,15960491033160224933612105974315428374073422398416203733475991000394182590736278992636745146619606197180907,13731884475261823062003567517894025399295959209873103755756,13560244974684843428183712231067899646734812616684136929773,15239602722981152996684781256358168654894036827261415761588607724347120700200782502382,48615614181659171978015593214880724070325289702023460867381743,302790409734931267882000147081514529262862965232,37212286064125713933346909993214386425141745,2497266305541217140544584393113713969313226487339506,80553703991697422128367353965500521416641949215252187879414259,165927108565574592062702088982112045791522059105354054212084,38483127565707434734648606254458743542996873622152541920634830660574803441280097652051229913629458584098482264565,93546453385864157687821755692144295263619784907258,8774372737987174737128114625721763489069401481438637780262520064453201043401960875316244226435527769795700239015975421,20455314671177134640306805027000946681654915217544550911]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 6203089895352368333740911161808432183484480824142457156780459719457661696167280027531999981148336585513895582587674110541087157094611548433968114436633482087585519760121759330435829098828688693584496680914682048997278774993468235837753301610806235015175417606532701292049951027129268841319812053852415571496129185526022752011128671684117388858066063520311582970682779678784233692954320613027151805890423300576181162142483392043203355242281579158037780099795780928480956474179904017592086866193941823679531258931358350618867756387663282540578969306069727120448137802214557782990739694857644144273900466036129805949919805632499146523065337765731582412670533008330646533774328681083051132706074456980044565690849334009205901007762189730346096821166549399998679373618224814072538988207063500617714912693509717027240178685374234314734982306018190873198765495104754830099150880820621816396135269024211069596804977287254988425988831888264088512673581421364693771042543493105573695934684890568609026818347754926159904546648994614764973153242664876968978240106100257189930222585197165141108464352105302965351648844311484252639528634209747238924041803821375145312987184714567876840219599940091661761320199313912487572358745373269617641108042556169587987891179524982329397154103955859623668980156719154162652486309767797988675719581738875605452370062868949007206204350482577831260826750585753055725684412593953589055946463377152724076567057673627346943418252729228434676980944875251638196443096775145168366133856405064499311831042130930657775169914821415306380453789641906205959157296204329608153219559878123204671631383153400431245794598606526621548071758619798268326536252804052061891046170910741939206760287475077361632883448566225765498156387133240465701121359606217467397592122761170307178138959067466400176703918895161148351148287545741170159578459240515233801369204832148108537364681811500135139196586279901707148491231576197828371438694579923342471013698220654487060510923499296649124186781131830473645310792793275806764211915393959188789201908956118790294905415155450846342316556635093340865835023838839730280805125257394762249344324961275524359406882576047102747314262348059524170519863661361051780345426242514418354227729265713003563654062629501089470108363076826380633574854235849861515230858767380073699058589187866307728408605353234892878621126130107791583817105617081048670822275959938287252828107740174228595754459504579612961188667424491185802842545904807069195798091676083358170831463926987095822449310910164336920679202569315430298498568291270904908236378547888134771910045481487933376193794826589152827835825890451157633138030493701164469771461817392174174528099007471577104702691984868923828092316493713808888906562194661087349864927598648414857312883751280016161021483323614007559532906959696785980279273627715466639052535830181931966806603280213713692140020394090293479222829742259391789355852659039396092633534149641114805397819028995746707259537086408525407529214465640283051086218332668971544)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [8774372737987174735486942255099520729055766373524218415124490510222017071519091060672564432786671514082865462120651269,23238612482852622938003934053403255117115988487,5476880083195710240937509919240,27585275498158020602459598824315403,421299992245101963597774311313279294410725755337803535704358558238,29856974740725743986936139279145572,4823762425928791132283114849390493961805022875072091323569030399709404249448839375067425439573777099650065359692602864050641148533,40242836246231324685605836648913538,588838186758885636265028668138488032446902206429698647896610156214526885919047775276785331979220817535660938712525188064451235,4823762425928791132283114849390493961805022875072091323568588660953643100665960061925358214911106069684700627989245308307027106485,71879661469590531770633382341124027398303491995812823229560087039375947416982871773550082431857425719899656901592199830204,297767842768954025997260547760104413885,32453598575241921600385743707183806,135573314242,3961619713264771834852264876739,40242836246231619887554211526122181,297767842154857184562405401256725060294,233962301564917945138891001122389859016,200727545010051708318226468935083858634,2496984468690719038062409585368878395443673909271249,1318096325729565688794539526595018076862191582042385765955115757,5437333711378062570549549996885,71879661469590935446553515013831201083845916944889919562169456272426804577373613161214080964045480767138915741412173650779,588841101883072241198816454159509200825808109537684814995607172435606203942498307486588184881156063214736676487558019806239585,588838186758885636265028668138488032446902206429698647896556219862531302643334757852806343424036193572174749994785424174848880,21724294663936753469139740102151304190276649210402206078058118812559389346773415516250791961801707356645785506226870759015217017071747320059632507,39520683443632332442699890092056179961033202018272093080110566398047450769849044859721117550355087498337954387083681915002562831031176,588903610486566399777051374008003859509766288876555838678707058904579089665535915597191881946975811842227200041635193387326347,4823763748091192832667613823910504475576898769797051250582619524036480979440081139746626642332946016323049903681288172614069623718,21724300618426814283724869671993207411341525397929603314195956762447806793239121703444597656765522290417359432032561195896170965831452024461433803,39516440500848458109804421952381812566342494111146005282675710791111129694823947418717546587867792058217144003568012387589595011849188,1458056990842905456732268612687180582205632656752700393087310952185787243946925785867864431446568401413254838821080049229440579908411726983269744168246259,97848889817415809798199739592105473460597373281633394214428263138398066276704898763623863327711433848441591837942019697197834247582543552444293493867418218503167]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 20068040225553267076365544797907698691141245515949698935343102294338112993056773698463359089640675250276449261531074587264638401769612577296355109607456895224721607723645647599612036832634958116706704930968709240752744701707391047534643683898324095622191094898010343268191019846974060059667336387020182285090256704803865572928472675182458130921492178039592388944482224354693338477214679361787915102454736662346063942163741547967945736127218008633046538466509843571524390059249921257334251673382315398752014570107669050050046315851469197985237295351848615875548453364952188593970156165544377413011218279705128909493633700080602795469319985051446940210349487943108119283832053826417332589288863515603356736415754260501461843022059349882874648954067574708146249956409495330183344075375955370241011529139373750871007351494635526656686322623881311009415537051816818636514843906332154323334086821321985009046230590877014755207096333901697917018821677121779780700862417717294858547918555062283152414878858782728076021858019065197483423125620228291142872625885740722387550141745963010704108621915219641126557890296538318802493079900534469976058848480521673700215195996697272224507745405439231860255407073183041369226036857720292432043369622849129333236800792030268774556802993503472230819814852109758067570244587344762787533825694628068723167717772434968908600532893043171861966690443321440013016584800780519828280320190051801051007626003408137341931644791301913927869899792440479654462614532214294400330395020965986018770072551338921215381931466836629930497544841253544702022914397592972246529494037335663238689703013142496713176044759430138037711253938625558963196708323169041677993946048220168470594496651384838101072421249814715281223609200435104717415450510267870548277373664962689808505852595638963286697903131187481597252429331086938926584294852996622590766364863289885306091165151579622232968153935269469829383669192147129750965640937391332860114931368517908755232102329121592095950375670000227483816807155624427829453980773295174002234299085606679161477148254669270372316619340021534414277254910152254247993189079025587577394443583982185603809580751254137562088574561442957018373224103732099563355925991290334136280962457928922529556402792423267305979021114096423059252997668551318609175047945832091063316450330695823399678900106843692878846918878495789010813771410943940531233729554804485203504445432144104933815979802801887989999855132135929499748450268638961999517384901653042755056205050859463856495633838810171082648660712306974158255378851581305825554198838955469541812846983786047480896036508180881005477320303466848520261214616725556694113105655140150596454546896988010808214578132093874967436801330307903561066018090119684995127724724021050767216407308022735057761363106904011535029907986484786087548021992690252401950393710186619659376853067741938131929897894272)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [297767842154853557047076787825896594467,329669314529127012267150834990901009659,372202663164069242732033835730715385093,8774372737987156819170177203278132079106095369764284486241694892412961955461059331523181208262897956603406336158440724,588838186758888792761346444666228648382156481793626590518607004012242614027024156536271947900073532225060063153966095267896730,39516429670107445246992248455972386482485720049824176315776999258785022371499513866353842946807228222455324351244301024036987139628451,323718547494805416300421389137322295642062797213466763434407541376315684594314549200960501578902401383480885598798755027527678157417192877,4823762425928791132283188295107735634965909772451258617409631189243960628191663781203818728257073293329866357349611719889531280839,39516375516402481949827022113213356728621447471157466219064558394095300286805286626138994125668233962650237693538038633041541176860116,2700651025758571985986024825398613331320277,2651904930440399919589773777381960971895248168193652959163140221622734359721254320389778513852626720063697942157841167418792405421262544936425,21724366115317938009454147730889705606925791941033070627100916195474578773563272875363035023531413870217931186342003380920279193215760790685064683,367550364733108006985618606145203707372,39516462162330423225291383993729694665397207593213019950230008826315335625223952965595546128467103037461030722983777858958708202118651,21724405197799579382402620788632939844927604157690897810664014056710356519552739156424745073783817258144441723770627639798650273044424400817987071]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 9241076399524980211308799105239407525295780965529496610222517197623438221053315111982074172544872670885472291906927521726681849248999700320108554669624275703455132084020521814331862826013320609666283628739171102960798925528577757448467151329232633230535707381049347297966999102991834260587673256030206088742389258832657098471922052821852233316868193272144800843539252386374973109405297884305391181814054314784921581063040369030174412301083405713799219496628792111175802150352757553994271231106305500798032700398613372179635651421838722167138912936818985621920809397169028021489082076808924064318764682282994687186342086809950540896297990198735375973842054897308609426680018245414959390201362311201306203652539141274976234781800249425965137805013811965162595891695070043391966317983030376131936182848238483591360161544299780841610531582128101392384804613802390707619753885990988793751910815537098792314522840023761403918282330235907610147476904605881630803093266276067062995124802480112335993220888514071384871404909264188436273295494962467825747578858290803048435479510536325776211369041965719059948443461266672977107830596615840721585492641372350055815006128366941921020614164280737139506565021251225085775786563962337619009150488353055490322517385107129503159346018136138591827539927166920538573821922522563107696067304994748196214054620285822821097911363612318051940730259196598470489148486366989864780401767651399526041347236043452653372490249316752228670734565045069549352781446434406295590153994740476599151955883438282884944572010953010494467559085920882482535850659388673729319277753818214358769565759743630616692575523799709266608259823820109178360545420110350842558211999048255002872061850898515251381129275070026470625277235376246346349600091766725978764132492070613484840668511640256257172080993269551616226004846519561486583172703567711477661441652948777422393424953037608372791303311058641977403552494632848961675989883116096039855323651733247129614194705099864519083942421443750942939645933577477657505933892636719287393751973028035183495004976289119940998404133920155822604765508591562773893627642315451258147991810994050070314757269732551544430498116613898014936325633275563148468465466376056063003191655273195797621365429232410491667449202911501987155161353896730453921140380810565293133618965603588496270150556190468701739310539600541419005279390555959102545856894048512875791670816776561680315368003164445289958769406984940013428132677008070804896148056006875342689887113435751830566645693870523750780967129817257160139068781796729249025466784595900414803598664088640784999791858444602813380312118878329781942470245214028253134530434475938467164649484529643227173561931056374449713348050840930370537054697252329741478242040813569970369448818131326994774024242757758782661976229351885969740880954456)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [329669314529127012267150881179784617643,71879661469590531770633382341124027398303491995812823229560083423667163353721027660426362099557578437448419922669016817352,588902258840146139622898860668555773636804753131551457002633407481386233738230198787561649854922234375161436137970828532883150,766328161632070850193198898222350370908311257701261007,11169736361552393853588130775953764023676803874859246883770512547540,547203734058751621916534373034401496,8497327381918776055166777625017628704502434564693177608378508626454598312196121113204737666830868206696278635959131874,1037271408925626100938234802759606551548397366288823971762334319947820277220926885277717500905935802202285381099244,8497327381973826746106080005460749957640664669492897583891038937562660271490466203327319628550928813326212876172631797,244591987919657472651088220817162936054,126620045034866467399686865571241034124560225377053707490519325798568910769800140248890219250920647181813784311,313496047050237250604522775794385296515234545748609682453745092016985467412746868202192780876342076973549034652942215711267923464271535868,126620045034866467399686865571241034124560225377053707490519325798568910769800140248890219250920647181813784317,126620045034866968021648409534541595457772608865830567499391753139061867107676973581638449088549558813552910078,297767842768886324380366606657610850049,329669314529127011824483075406943395586,1037271408925631569065046760289417482803965160342237354686328400745492923177983909995039995652531030792511422570248,762068185670480891868164426596061123648048096508855248203719225346335022861,28272963882778205114637059206242097507114417593229452390200580731978227476,6277679481607007854838195223125228572061437874644267573021,766318296094605451030053127822903878407445277968178974,22068222383337875347114789251260192,297767842154857184562405385863562272545,996467079677526591809877011977851366022946,271180036964486969688920021700193296165,297767842154857184857697454617018769190,297767842154857184562405394659655294759,2967432401262328468134889683972356111703848,40891873363220765341764092290703146,2439314162932590055935668003166453462212395,282478474928658755051396314668097871660,37971087513869094894774399753920301,22068222383337875347116988274515758,271178820010007230717133407032022146863,1071090422124295096199635865010361907007767527616987030734259079047638801139662016760555100015965085762346876510000,27585315118283906832701541470314291,362233777476504391001411351854187454260,233962301564954213651349196349211909943,36348613544293942338454814940208952,297767842154864438560189094981743419193,362234426345247027546734564008159649594,69691372300930018442830211555131,1067783674161029210361786892202904549463630028017654246446557525047639382832272902892520373039545945782302321778492,315253781110015244790322743802302286684745541995983200221109411043765982844832882992256227801718190319166292051992381,2814966616771087183193542832953711172329278,2918412456315052476086408713612968708611903,130748342543648562656150372141591989240409476287825540984602406354750294237330182558056183263477238636000419648,1071090422124294821992210487144327902528215490988894105357429250678003276099940036212071634618025363559839617359681,8589247504806682855256203074,1067783674163269775322986490042933631432533641403787899583269574855538378705160560696023773906987105793729229856579,315253931471831549754737299788427936848713977466285481065485131553764341666088803791284464967435727001758814913535812,69691377136633296910143003402053,315254232103636858709805071028173100987633262856809740505329832437490850257818181417760650912986394773302103981006662,1419778842228910788345525106019657680852644080084294458498389343237613554829280021475167435935465557449471881295255215229430665420615,15446742670123875334961478246847234036684878223562988770051868959004042540249897160396049108081800551325022003189953354470738925445029704,1419778842228910788345525106019657680852644080084294458498389343237613554829280048415757912297936956547667875601328942050042221535049,128624276910164540265896841927230940761327327911755,1071090422122055077250032682933770460247647046710772459860194601143103286998976244340891473672644486066568010243916,554506728604706362029141212902039373,95279608812304862137308785625899489666564814496739401500156038847828968351682915413350351218662925204594977298823525227075514798836038082383,570911791224741243513593725497483089,5909961374666749822463171379746400823498030195015873732434,8262794439988825035890597715,24309206231140994810961018652428933074285666132,359572238261548639196685206006008061782,8663554595559765987497860505031337711942682471071935946155116442343824599702613232833679093823231212561101413184282457,38483127547789476163007239574557728707681701678850151531690400063999538355330522307478048637857309541676888465244,1785870989814090243561679597899646721171293,2497270319642683110863126037706708514221231058296671,44137058832095888489216994376163174,21156323115841218981039385845104813785398110980785949822475953823983313159292521555229757002176329643970554263403854506860486,173312598964971263036406507496868767480645174432329663041657837749826168470488898659282986149148917825102521073597227153034944464,1419776811216997987256666690413821644984339525338669182980921901593655066685999209967368413603425380380479596365850645056603503566814,1419776811216997981099652173615369196641931189352475785623574354324001409979187428448698546997655289763266276400508787161208801304549,749675749633731049054844515108200336251895537805558730390344234626961219558,1419776811216997981099651953385746000398574800903309969237669400921878951250171972392113314358396997320648168339089342304248087551988,11169722300844500599651011639076200158007264911645480423756530819066,111089621696617276752814539252657707796381013590086592019668991]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 88664249025947213777603287816080332734301887142142781902884543383724652865719639808975555440207453256866065779770160552049858959342582288695884484511980227966073101698438486902551790387183263095168797506723329360955504361344961518374666250905480617408716214781776948626864661653874272226902587020239659390406418889659755448175250844317404618952366728627316997297293233139697689501753791410471002426250754962168981312734391368135619400215494372724807651815278322592349486007762239302125519824273522657800520703501292006313553129753560846734586974574028166207400902390396576448325373366131768004001836081857154604228107029545979539856504369579807493516891801287472374241141619913279840518137603346723263583874212521654702516317154833462840758154638446985166304061326512197619638512940776258155644783099551088121373021790965736804571857867374332599719664250344752776356376272559471348137236843145252704000800849968747894758518520500561843223335930259865970069461643306518389083025492708781284303053840546822249549501039767153408048274326522570659776153277559503565357440430604109654828688211337524461218461072442351946659354606011824559698923563347804105903779269466973175564675605707467463338979686754543662644634190831732241680153693263576494290456281749621803560718229082218127238960699250607919328986490067330851465983749333310081388851742567204938750824845687107743391682188257823937685716110846274885816999755304901910523062400116747228818732748454107620076595604825452590651317954090879863540886482216199775839401540703276141271740658461753228719844604084411852459372206138643560122302135218479646816249552563296070530973190130591794071380954594487746244891322991054759998073392541247791058177011477840398853367881582576296307618104445757285901486411221110080280545697171125975621934996000073119956567678989248594052619184494327373212668615295308011549019817521465246811704660652149734896437524082025418531865219491311613339564773764108793586322660632970404167168181501192414587098091210843077023152848439629185208850002591346345409057745255854890607095301044325321315868884911403636649002309178055877194586417445592965419515925065567428825343450114292534922120822686913148306287153803268372827384575984826056871167785208538176588363003200318267325812291946266225169481815031917738973207461374777449949571885475861060433706335468449388678604362332905224432314842898940934229905444677948912402579222552183552451615351832451598533397144325722066391824904276450020520892502759914943405938329672503584444360842235663721373355262423220118482465435194255262297032153889374618037226158772775656273652322981279901497066032940593835936792036966850458307663770977020196065864779214525436508239781506892595856622692362521836566153510672599036061151079352523983262840434566321031229602543616806980515474200197274562028093703137979641621208846866947277178199719943741687913515297324486743583116141082695759060669271878378359818356179485622979373089928246191519016432103799039993266293157365720109517088240604504919408541866954261652681384199292515702114061511181752)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [291121297022968532131775440974873075860,996467079677526591809877084046440520229030,315253781018275305346241382436526027104230388712673631645380762576803846377613764537771622440420745241966688298180838,2526486682619598440825705595806743249420348273596786604535913882677327826517351421322247266308586490030825175028359782267487014296458088259859,20696996766808238716079122381030743354850929334308900632613438965321579515135961519590401961902088793767303260596931226025923392666450925908500780,271180037053622282836773182719180677421,11196297258388647817269222754225615856795361593,8137784075376662992245740149289040197423917898076938934682621433664493462968865715048179882322865325475847471221547389,21156323115841218632373840153016947028368159795372825009744539162176995561281853306038176484579816030876823522485349679997318,1419776811216997981099651953385746820751144674136038539763206897267887436160645821562063575656514180563495833477648059473960781324691,173312599025512448864703634474532372636954490887753391799752728799316377401195933573928475522705357560158954184590878950031466942,2582558974101711301396409404920021214037855344334222390438961215848941812635386268658696184150019067278296188771815760359,560908572077500037921958973563090531120942922342823885659827450121774009298033903573470977302611379009885158922033526737052147,14686178066389815735189046605259252,2425629450950525534498913369213577076148756872272257827775621591536548674687816323063748534890368236826085346767150703153273898335367982064127]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 281140502082893264880753960372642278154561473709898067896787618575909956181806585900480717885197068599288404528248877179557754666274279783338745653517285177488677101053895101583594640735186852029894431615716968549944675855968335357541832429878128011321152376235448498813746796309401026129710120337458384451707386376317225511603477174956272594737307035368005016989054085300816578229187303659527891077172400623318633466122572215048714918050848671792327539551943275305504571064985576638903530990234213032027589201425148108718686483742981652848388553699832281958130004067423486717057619855384674771951156900681862189453343127052370012906748020826116777902180729812733059873175010608226453313911460264111942728056542263885716850099491087599512482578450416717965254689548676381009606605119501248053773181764802056851029586806078540276860605230882599587973406467510952394879256740944712236172302155334240079872028048980273374226020660070823542110184223972072725675974363382322889749010508594681989188987760169704087177166333354317522036371086637267829667927187643199077269032517811600478334578935444455720966189179148788356437637245785534426362446132047003988883240030019182141045244642325255805316533042845032145440019086413629208123094211726172703597914723485622652868292845051067602787877341794023822127407596079869389743753867483313071629729239300905185804001889223011962334340100224879805959122677795525931218943435988383588816758940427689185414612757254888437493293924591988010934936750783573175931131389063264128527687353088195484870850928186620896963856040010125604590036061480724913702112280830562826991313651556409899090782941144057653056118139740479354949642925408280878586802994000952137172448640976938866880793169486257639886786780625310887520202011798110075865421162945828616019757908943584703546567403636518520736273408742831170330339772460091179901924930167498353938288748398529187653699513177418495954348521450256363912969333720408722525661842339325723039166015493439361473492969413690879034926867096365481783794056582507396359263574246036126520873048391264944130007962726059267122633163755990286672691625636485754801977526849507412136802663516818629742321970493378450837671149487254868284807292429404937816032738700106955664100795601437581457858803009691712910045092322713885615497950527661351336945608075166320211341391693122885709932406121012814537245007656432011991041008927814257551182476614707779066012596119070379479499888555956127491018015046624768244244018867322068996188745452858522472789120873960793459700743740765212667722694901829060044144110436253047834074260600532840582165581692122096001012914640915325242284361429185426760543304772175510264121131302781197801928853201443984901899980849983656418178756066092933294694479909035601333609355767012407980836695572941)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [36348613544293647046386061483713141,33103031866896808168636154989257561,32454242362093741034879657877709711,38483127565707434734648606254458743542996873622152542925461518869238349332435959527204868665092035503584098493373,5476889756373298713031999693758,303081509101033622453000683732127032255,5729409966761756082274849038948816406609812878175636348347414140855242,126620045034866467399686865571241034124560225377053707490519325798568910769800140248890219250920647181813785547,21156323123229095142863353978550292700430976682669472836502134472725059815745990248861682511322563850180172664958785471751129,4823762425928816990300950074705745087546625898853389029528428576868291494918584437272248098700281253380559423226963441486829560795,297767842709465202494686367860962370524,421299992244994196849624447757333476943741885115718206174490633189,588838186758885636191636715434542562373734656831242375992248080666591145278604265088880566292133982900639444785206316614394865,588838186758885636265028668138554847233888745864910571987984453367407478368161039272815569223140966684890978095577402955637747,4823787628738065382502600202544858148030412873961319064752319357718181790395759994238250640619021544107393910815259299089544750072,281815159173340778526170805745641300985,20042323174908900041946727829181572672664059177068504059,588904074484591368426691913931750142527934448902749714066861190244168943133284608210807929778011800897459846503019474852094975]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 38052413042911162948171930571794742913272130001279229219839520845661946716375945923646465226498245298147072767705304329451136303402627511621160398736475127365671759900532185283803761858776053354125281567585789104141398234077344438844549467006083406678141414664397141061744701875867827732712053555553573771311886907172716844629591272307406659747485077078161849829410695813571133047539704063304191746648039571948919537547313606297516990423941273272195453117708505349577431655277256334808976325246552129320460711546697532176297433932671452014089328825920213685916933698776337222676617399333107151076314174346386024597652590198381536387721436003690422429007438159422950588654363515418542668077870163401274936632748107809565743516454737132033957426971180009534307795978865041046318828369424542652326277972390782280214183851923190474509777743161367518201750945087201977665614087112160416465930664049609216862090589113351526539459526660550675271229412182682967401747743881012600531046748912887660032912242038966628967346048914649982454910367858072798224302359069069058537613112817460590705420232682615745907611632436889434664119733591812403201667608238724600510140815351144380056368339583165001048883097675148164034998230234055655030045631055413256797551656153544459131709265791567210897353763517789437484657921372502298694419654012263768948669871857403854054040220506154340286247731135611941863262662839940036097204340525918414376695240409237464041021808607425815074997153606012208080162499373712440468730071224286434431256454375015866702216522928101931079034547313687287524915193722314153847633864716228262842783501225956802568762711352931335187646526010964416029389440333762170395300331693576202476072663151466212342866356908405049594018789671841765621628320909398616081338050716757712222942600952285256649360350189365969607560235265538056432386914232264310245365942231985466044981148430637407576820353667423710056125155592445828321409933583955809352563030899073543917818970401374786801087287204034167943841435252853532181300509532261487776323418713449109135064650731970051479168278469442181409135829921694854567376447318257040408148199950912680897221823370583480836439045186909321328792319181991515912435051291685227058984498439317977930572338066774799019619177662972799412803393058845259209995720494630817601426349089950925951451235511827145491507943105517362420467845330514176545962842745193804289868672603628514597612331494496414611638692459738571601718275683801649920100063615896623307349917553854996086301326652763958490955644865654160226013049931759796913933072582056427115131423152964490264235667576673081603327263912114877321640108297466719315728265606666372910776879156107076397814498247444052992142533081057739615787297731460528866049630809528137039703468323917754567418079663015780400329369076472)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [265862476152238097264488883459977356382,372869223916701303866141886731736065121,71879661469590788649202802977165839098492324239579873805276500620720280415120716565750573147598511980893331552208509052188,8774372737987125455087240961586667538331544860837599397502933942312431415084167808071991330819905457515040355991528737,588838186758885636265028668138488032446902206429698647896556203406681622890999840955578460396611265807392543218524096032777636,21726742610469722996276615359456567158857597138293129480669614939544006642649456995872571881369491254436787783106880688779613233022076090929227196,801574085317812306951672763616251144487108702694916365462014491711979606149095842480556260985086492021903934672700556175053075536468098155723666499192801671147267583]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 6781434820164498930088829212909370131041801778722127769571173215506166627323712742011353071610746315442935613038841564057962453274376874814791884954052560025555255808288801992922924264058518175963134732200828096827379830368298352339458044009473437698589716040344926869166891253380951928076786649699799880781396533632876006692825751966689993665159088792947113164081552028284768937023132125290486394333221700564254778183756497634264811535338247356915980875928844504860058688637768971978159012284842666572240978012140741657486615858928246513318916825808102129884410063599865757109623848403698805211859490736286352445770040913225984273183974656244973817220013864702199122900668116183092649156261494907661365411827625830223357730402638993228736353322829156253073316255363428880645945227358124628254739923824870255874526159363815443971923425369392570502795186323119697988015724716250540556669659568236574908093016397730376422723909710882582219537199335539686261935803529274686147870470309818129552856881674206116274415658916503744447769358292089169209235668741217814625201882021312290183426900923321654673332958957862658636044772476881199060404697049607726993036548303874518747014053690400817624916350339588822677218672927735379863173243485583597493787836377793594267681199312274470626376618676864512849534224695520123481612221732388117055843639932728355085944036491903193236886534950594259188843077244932817003735447506367222775984036603243375702790306717903913258985579618357301030056523897299062835500975679863121487949804556203709769223511900230670654875305667943083176259948196198169187878267234654352041540376093524154070080889591346484161484898407718751032858774623522419816876488644652097625708478108675743031622311342363689094836403756120852349520989608373057038821825716222138955907783013867384005400430445066908909945798283232701561926173233675030988835988969010735785359216537480909126046497906537800241516744659063674937130056326301359555256842538965741919496375147363415334082081500321360693507759094373194440468051264860863760895316652504117162629868729920178113045356702565873568656800338201006162241312771947524810488733238894848724612431240760192846017743422616424341020216032143293254075929607599590921519460084958541437627636482670122158964705668176890957015556737865355276607311873195791846837912487941242612296952703935148436105347917369224208277915535056735062493699223770464975478715808223216963471635233818036916983778009052448082092341191576910090298290994694944116538725236327387452244678751351611371372105251237900847456169934286330095714336219320182535982788350651858996431549570141235583012523778817900643847495194595624764004715734737873703505640755338435529904637101157264135606148163460488038265868993843553434327619461828881691369258936112139118)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [32453885830527166613062892896102175,71879661469590531770633382341124027398303491995812823229560087039375947413694225475165991522519089733109260298038244648791,71879661469590531770633382341124032868980524146901121683382229743436881940610029025417483602544475050521190185944769210261,4823762425928791132283114849390493961805022875072091323568588418307540675537203474078925373455316594151223405510066785792477472721,39516391762513970938976589955486206686844889678188406719081637399757583257951596650008872849566485521816994475092848499862232289617878,588838186758885636265028671146224842589179726928764791514724681526949852915622976117260498707703830647893549743412190952663005,6566535397147662603002409777105330483509833715416852641246632000037610537454711577676468838742246169654935003553877802274316155280916711891582082496119654442748673632255]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 362853714790523355807090628341484418190809934328812741338356975882367644307361810367498515456862420524512138751416354210676380357072989565113478157906730861673199146114445686364252295656992080426794381453326589613996290696073951894567225468059684398855282079891344393694281760791756278823406814761619972570309408607547816526564163959880053459697397199548114927526648472997591515040531327375659250005417892942410301913208322106333497463772285596851275034949373194729552183692020970229624109743184853767308771981882152799809003183699782442711387539001177790132199475380317693827408152167762271782141344277788489179761238423514783682442554311001769192548732435620826182395155231228870521738316129558157656477858370317337187538628633148410213223664617818759497133187041326204428893200101820761125427357015089855213767263138717691966736115536920425341907224940650264366915043989331439292051199048930738713000883270855399804661919196193619889592126844770707038388597911251555131408646331713401360575152248396096324370443501357069609531497614802327709367593335265015059696519465263389466498088578137217674830653310779138508194697699802357832323905541841000140821888262725991668253034830650213365026417827526314300187832112399892072190539312506448664744147106128740348342268345060192537443788279902482136566589159963908319514050880147366317618059159182548759388034434959289002493455138355136765096489336459245541511603502522253299544200283376735147662227974754315875461019601142024522878042561448087500032691103802984273493173459347020812538808775098402394899024123505454872955478919499367618900728366273158517565331416264842009604648654149996969474393149132150197441137737485890162445010083409109511195269681966035143744001417403018344220469388916191399631983446799207647650114943577196748777878251570335485765615644228708851901103349484642756291784018043768126046549573421915039831944844112992796533574283070099633620859050318350783692334554459517432800551285902892854365815055586020647621075407416606737792744158170071582981791152899836051840236025949774203635959901117341889775600777846132296795256363813965936642036471510594889832907987654468655290706961998905006922028102786567612580496843911857751446361051843856805989947211677899701865504919855133440252165442504789175714348978571040309822372756492903577914439509628998539759237802898564400559634838017645821117028674146627383453383569596782682869022951220312248422837708279777806332816054497056757829350161548766772754450020218805583280000545949208799213965548444299599425057474793513624764557244463341288609082272216562436880182613167906169348557235551865976296030499787423899379006926270276481353037775370718694204461696590473310875754886607770570777289847992608736158502162599916817353892)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [336186848490520271477762123866610831825361324629504210156856911700122673450074374328541049152502236804574669621536801,373126229299640095739273723960495469767623580195565566408058436766603037610853009276741923766456845217830883362449442,434691863981506469508459724116969866338060672805667826826727645210736977878817400857076714789714525906591239597303847,173312598803576951717893799697593730646194334434293344202444189129008600258533455779490347394994688127685409411161542322819278894,368880972378460000182699468181652744241,313862054662939795986257278021062068255519320114,23082203481010228008540667728153538671266552267885495350976450265516615737,11419032453905901507459752503605641772677212219,36643775990099492761140039971628482106685560134148453970852092363818038042667817742539714703277322432894297133962200333706648040351848,1037271408932351623510601972518926072047410651921577522072944685707480538463344651531881221854390256275456526493815,6183144360606871555502117058680570558887027125262962514367152508291991630260344,908368939305986477824219035950902507252092736020338773506533369990,9634907500486095264242119660621183143820142729,126620045034866701023268919420781296080059337671816242161326458557465623727475995804172726508480805943292045450,11630811622595808366370701370349058797188087707121508972120319312448370772244122507917906147611296237871716105438252240496241752403978380,13731926386379971935649667007890694231432241874805116217488,95279608928759021624569155027706429279322180782171437067221132301433754439731667038691389486620367850529498114348775839287866012847757699220,70296016036545430176625379241465517178408696275690011180437716236376616443181048069802808107064750481678036021011393128608,2582558974853244927884036037844655005010443193094440806089624980497011819116936569689851466467956823485532795634549106849,996467079677526580929101913581822694664367,70296016036545283392713955876888774085871396942125800200278409466188537808264493532868870024561794424987438365327952554161,575864963371377007510597330218344900790269764526524628968135445279839462350176704067599765764990595447547367308446142176536756,271182389694265044307278292403639560373,8663554595559795104999727838279704430332018196016659539553818235676974858718099158688162558021077053579580677971617974,11419293824661850693476895799928090321452279994,1419776809398902388472986007122687841453623987685731075697376098634446982479254128564834719017631019479399548468369523864217998960865,375712484505997313903807629481052284462597790275100393617038507824163466668545544878320626598232201228906482305961410570980796645,20251759279686958130449629493872028379538087189653072102,362234832399535420818180432880251021543,173312598803576951717893799697593730646194334434293344201339855782112453684077837984000690033635838259784324281823024416060188906,21156323096139764614000707970897672198021769340123699243462425431189456571301301624108477729828699742169408871595024024971503,1400966981459696619923146606018695069179750586423290096,7346998535852675909876815303982484091002699895926615913817284648216818,370974035331798189210441726902612392800311013389375242841022960897591408040494756309737656267632156804498318428850211862096226550,8663554595559765987497860505031337711942682471071935946154513840577227478349284997049051157847285386438432865871046903,126620045034866467399686865571241034124560225377053707490519325798568910769800140248890219250920647181813786872,11630811622595808366370701370349058797188087707121508972164783474715581069480667985415076055784648946132851040497571720837255622123694329,11630811622595808366370701370349058797188087707121508972112904998135939424616451682584756972451556166147914819211705754348838509887990010,1419776809398902388472986007122687841453623987685731075706423570461793488513151695510777357359301541839442976643068049912337012992251,173312598803576951717893799697593730646194334434293344202444283497054681258588646721372412625995574279416562124102603025777010940,1419776809398902388472986007122687841453623987685731075697376098634474961681551203358316862048210841320175334683276802212420617611518,1419776809398902388472986007122687841453623987685731075706423349551988851572316996029295211367343261039341600356829912584951049595135,1419776809398902388472986007122687841453623987685731075706423570461791842204659473530816834406197000822102998654280822747933431671040,11630811622595808366370701370349058797188087707121508972164783474715581071127176879013943966861831854997914772106883963341949730994366721,1419776809398902388472986007122687841453623987685731075697376098567065220580308939740901321953843903652150570546015668619185301334274,1419776809398902388472986007122687841453623987685731075697376098634474961681747410680225644960377674326155483741487410880995951487236,11630811622595808366370701370349058797188087707121508972112905000013618886096874788292408483515413908079946892066389724873161548033534213,1419776809398902388472986007122687841453623987685731075697376098634474960878082181228821724277229795149594033422175305321024199960838,11630811622595808366370701370349058797188087707121508972209247636982683543388402599680470728700366974039802154557498721986546898764409095,173312598803576951717893799697593730646194334434293344203327814869230542025963419382630249475843859948731285346447373339648436488,95279608812304862137308785625899489666564814496739401499852489419105711211854979120117038524003301364433367084657373231944456346997627136265,173312598803576951717893799697593730646194334434293344202444189129011412498217564218365795234989430697922967332274387199581071627,1419776809398902388472986007122687841453623987685731090536857581120714776803424474509621186810033103902966173371529419793698591451404,8151566181430924388969851149,70981926160412265270752732771528817207527524376910273676033360127957725967779271512126307654029787093153197801066654181646,11630811622595808366370701370349058797188087707121508972149962087292800165998642855753610353577582473683593781270784265509842177769974031,173312598803576951717893799697593730646194334434293346012800038132028744639114974453989478964970458805410683545196183987628910864,173312598803576951717893799697593730646194334434293344203327747475945892378576918962937240847950424879676771928912238616747550993,8748303088723140474397794222083571042462061748318344313848924752372191659311553155302731297009595168899742809534343442,2447661063330045853777791576620619288329800848877843,547204605563699885962787461979285780,7989550346296547512709916949,24309178991265429505331058824830807132926224662,228084408766691477658303410375519236136927648553599909901208137293486845912712050222897702746827031,229552899853887103347365204638184872386709284194878036654556529763925607011991936000841419426212120,1419776809398902388472986007122687841453623987685731075697376098593985670517548482129538479026987881323794362067692223995809892509977,1419776809398902388472986007122687841453623987685731105358245555636895534265956829404757879555502301460137305165646246081549027092762,45037020432808434809425880820303350089483776828378011384591423904962618687391003566224464869745192665358680476223203017074972,44706492448413310509949923166286964569569574486895870774949099507325415791772847893311870264525335022934884870210691337922846,46276500374290150932460722022864795789162035608936038670750140396102129545959087339646694639319658824447913998770121813895456,45037020432808434809425880820303350089483776828378011384591423904962618687391003566224464869745192665358680476223203017074977,45037020436505078796714424657118119556400997003293790446985549967828462678362570038708086327584679029435682758555462164130083,44706492452109954497238467003101734036486794661811649837343225570191259782744414365795491722364821387011887152542950484977957,45284916424801422021321392897630408696336648759405395904217293266056364850076186793392532281499572261253529463064845923494183,659893331653958006471756153374193219056574521294646499703148882216,8153984328218058826672089385,229552899853887103391829366905314291429360542438214193270212207863215570957891266971301242048981290,573443286565950768648809446177266656437904607831830450001163280184033624826484592904528564015171828295979,1419776809398902388472986007122687841453623987685731075697376098634474961681477643572355299383009640581702863718788812357954768578860,70981926160562627040017041859830022625423529196748896476723232839370777610424825283829130917995397665584171341791092648237,7562678109189880977342836911332732135983941269388126394042544130468143,173312598803576951717893799697593730646194334434293346012800105523667086211001546777607330815099897725185861376799113875898345776,1419776809398902388472986007122687841453623987685731075697376098405266043044000449533906715954382626583426961996079652381524748249393,2447661063330052499917770501199983807378297463875890,1419776809398902388472986007122687841453623987685731105358245003470227844353359915827006376941570845817323333541623148421945434941747,24760472894392746766677321336304750041831805608165453032049284211555163519100070401271828086661201207854174239024646548395230411169573172,1419776809398902388472986007122687841453623987685731075697376098391807462474898370412831583234455008355211413805733858507742498629941,3066745994296495423737342269475786486841222020587022020632091951841480524213836136060022701039200689991256362870829744027575343229239,300704195707453404433353687552607483337723980088,11630811622595808366370701370349058797188087707121508972112905000013591917922082249279986484372152739877892794032342030010112580367001913,1419776809977356645303761416506341769064803499418869678901337704812763517033474329002796334120573080841174658072920146406632075667771,7454838322521278418164168850984653613289392691697964104118129689471293,11630811627334505638330876750780891369311190979871108063768696534221711765215420000338744353622287466106675838126569709672456803852593470,780531672950517194452208230716748963027727202626905543347454549907839224917343922408177820927158644626094641845071638600279966926559186459404607,173312598803576951717893799697593730646194334434293344202444189129009002091124235142476119820451983155955827713509291840778643776,2497274244606488543072576429647015155041632352577857,173312598803576951717893799697593730646194334434293346012800105540122935302236680790113859861081817840911406905660013246735821122,1419776809398902388472986007122687841453623987685731075713659802922188817488448422131404078919426033509663344845243476140349949323587,173312598803576951717893799697593730646194334434293344202444202615568371731283076719972714246856446266352000711830781195456719172,109484816913102359272953596337067110468334485536313959277242694,173312598803576951717893799697593730646194334434293344202444283503636699487825578212043151059261119961183754339362123644384946503,173312598803576951717893799697593730646194334434293347822051499873188488795605159471637587877471481237669620550823014787648170312,1419776809398902388472986007122687841453623987685731075706423570394385393116745518369271545261225970993396341183102409302157989882185,173312598803576951717893799697593730646194334434293344203327612661401810062713809063690699591046772579701855757276156433746995530,15355887827554094465242938427641218476062127368507279754537017314167697951355673614589299132669916186630274447325726894069535853013739851,21156323096139764614000707970897672198021769340123699464453108261421173217034134653795857003225898805389204555225035144538444,173312598803576951717893799697593730646194334434293346012800105540122935302320491332302042426833895423185419224795286063397579085,4671455130719533863653081852726364738637097063547085318084438365054154177770341365822176552521472452003669791165114472926210533710,230287145397484916247474043039186547982972308198886344865100062782334446970594805817191576140622159,313496047050237250604512924240634076845970428177818679487183583731282951580412540305005662067324273270525474779247662760706699832489781584,313496047049558345882443697875702078411246393005436556606243367698852879404988829822060251123449794044676653644514158794111019517019793745,1419776809398902388472986007122687841453623987685731105358245003470229490661852137806966899894675386834663311530410375586349016262994,36722220968916273388749428577579929223145811,1419776809398902388472986007122687841453623987685731075706423570407871948870775059669188802364101944188013764805521797344599560268116,11630811622595808366370701370349058797188087707121509093677928257069135526333078966625547396637436075908782792820512569339419957001300309,1419776809398902388472986007122687841453623987685731075713659802922195400510964944760133912566415103520041092471207081922138990553430,173312598803576951717893799697593730646194334434293344201339855790340780013301701515715016398787192427662940896678357192209967447,11630811622595808366370701370349058797188087707121508972187021888781287005145974643545658930048083394271171376609151185238273543628761432,1419776809398902388472986007122687841453623987685731075698281166070357761689850709340208061478614178022209639587618535150197655316825,300704195707453404433353687552607483337723980122,109478809488669219427300061053307538050747698399887525885618523,19870819354314989210078288439701139272301327582122419679794915188146440317785726447602889470316753559231839409257992623527831922843289618902788466,61070035538094312801615837734783396733989923568748039413789809489490323827,300704239263596370313477010864701349792130902388,4671455130719528937349756507857956965049705589053830538717220742722071913704997266578587314663843929162983154201084383642016393593,8497327381918740217609730474713168268204795256267322026364408535956863448305924603627427975105355910770639634792819066,1419776809398902388472986007122687841453623987685731075697376098634451918992926092182961139323688294469668213604234731401905680001403,8497327381918758137208840202573997294539128453018824314357683454414359224255219569411674648658238393503984733101599100,1419776810555851232550203517669822101135276588373840538759996267350216289525471734933189171576333965146735792152480910665590476220810,4671455130719535093913573326445948197237872549929686151786044718988676198010364218632477692689410106126913081593559244282477521292,8497327381918758137208840202583944244964190017138952635214530749258319112283313402869768225543305159676332463102208397,2967419107278430314271948121839390065535374,1419776809398902388472986007122687841453623987685731075713659802922195401113762897724884278951723344897771144619065021496474437003664,570245987636659894419506050100066346951728324721328238604175456039588739315161401992879311775958690173240133813966916250872270,570245987636663201479432173883473048512910362823091782792888136449579080703514132799386336357151371466549454734910402278304209,573443287300326699957303306938903586054567652735621624215838338518240140498164358351227013501920631171551,13437687242533721318403664177738853269229781949537259989474,4671474962449045685736923116692162352209626285036263937352160759576991778665156891245943332164749042236207884647060483533126609393,362234426305629319069331621562286909938,8497327381918776057354228688216830465858188267475984188247648430521792830723458673625365626629885892546221671249455603,1419776809398902388472986007122687841453623987685731090536856476692994898263315022723001480200004372424681305376693704088940592605685,729711289000214429730652064488822990224452849581475871344536632818009221628,11630811622595808366370701370349058797188087707121508972246302010606128033273189973391487542779939282691888445550967009483289443996641791]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2147555425734530775179645481811816979906351024964679785923047535204104393485525756088545420986223088152336186058357034458607616159358925869893279420421769884491627156320335398378840155568707833537009566092840990160483879619846107053234952412901684970684988712190212872198911689347230441244666115731892155397987443760768267945293165323202526089342184789499382857209434807355255601458875938441581100096276684431888160546610276780378519970343190523278774239726847210625450271094959247633985528217678753007723839305968978341407147041073225851882237600719521986328521282692472036561722002645099997139428699994869594661929151698719858724824228297669159046286004079539987233734583773453874138804818488521739900993004885280538343775369018038863770134698728573303383712873046247625859055328274706231353703770444915738120956732474123094771551073581435040116047382125687192207974578454646905440248838848078544377907569696889245054645090757923750860634660627615256363265679683592416638311566293525165435955151407891761743631924371700848176201462186903757425120675879263154337759030552380630511728047035384453253008564197842157456685268984151253840705660456135086821411674145284338251260007309835797007790578945715995856684626947424888895108460036260209599611827896829791188893655604754206701418966457895259086235700080935953884959540577441956046385810597688298797336576197425721417197797535836021916386265780804445810987869072253622753855605919690355248383165846355144499358689462363851975045149055834480936712825747773869469651863106429407792279097257090762256581018129070281092300723974943202229137177559846482778317073170055797692746646128613595905730136864112919973398714311837779305397091889499868672847247626688929503711745847886324361626773443674764821597580877755341202370542246365415028082416217931206911634018126656899185881579437824927551819208986102504821970474746179134280695925381392217707846466182234771800123391177561687543375706312004643837983776782195701903668446328479304802923805456107832491273491902669228295325278601666239893773013043600370900583469253222924414160692642324549727484764679414359165942917174721884404737070359703598094591847054858132140937296010093207001143337742800273573636725965135609066552978765145139903372880506358479328515071400575175998331319664337639087697587479164980578318288577596918275558049939432052365424946551312333503377902447814973107446894997631155760816303871791022369575034879949403022740872131945589321569277210015184932983182385627581625723983613607982292559328094242047593494566664214768812423724091229338933716732988931359200724240447841367950078104437630678676728448563625680848222811149028036318575981521261614033631249121086102432313711413219426162683407672962041456212016521275470387528568745882864876565489224806570461383362914878859562246029253801859991345820699264586471409911496916187476669552596325372455942392935861929233502440546369901176402319683381444362654000151668974010374780191779780636784148725088004182265892678487164186647301181701571780735046302575158584221073485618642985987111052990551899555331396124823991308575870935220783666689114962174963869503854663328842014671450813558970604106713795097309062169850771274123946618797583465738676495972338041853888901171561787285917335898923394037894843005697970106705291638446934304086709031363594747241775362895872490952902210554643239788336981505208349827506000195743665967686660586674308372026893139324136094961)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1419776809398902388472986007122687841453623987685731075713659802922203627029317178448083582043220765943869072771668658126641220921856,11419032453905901507459752503605641772677212674,1419776809398902388472986007122687841453623987685731075706423349551988851572316996029295211367342596425343707898893460681420909423116,38645643509254721089755654792385998252227706150922565718070346838795720800812413578034418451481797665062472890094961630151546719283731,2568159617429996185064619307710813170356113649421225411371064046173342213688762129205588501605980239015593925756983770975338586529110480235028,2559972506039531145970783780332687845917247857253592261148561353005165160362153357242193841273669458073422360002253699998708246642410102303254,38268691077080916293380868899362936743076260183924399137530469354182914660606091437255337331123002212407197645734579586232590979410464,1676260544810931056515026775153643837512777406735624778,15543211447205755670831190764597358965473029150617674959916739628606753187484482251351,109478932124239123687034596447478268451062132796759971270666849,24264604741408547612135159996686886344465263206,38268723569303904388145546428382746021694165892667175346515263001972353557790806354572817879927533783293850981466185570269022566591174,570245987636659894419506053381209497691882335766957160612046604829003368925693864545510848035038765439917478678761665397369545,143573257111492888054181585656402389709,1419777488303624465087227100945087417791116388585539611794648296680895607334248031055844277803607937460494508313688437146277170490068,11630811622595808366370701370349058797188087707121508972209247636982683543388402820359828613388362577641774064202021163084980493203122901,2543514696833033769931907657597888243533065517792646447411572328956389730496010540666993780664420091385041623020999058757596219476180948069221,570245987636663201479427688378248090528276498344374172237516621535403481512430345536698899370407198009544931731756494593567590,2568159617435543556952159788465688080580308486826710760936819147887052734733442261654486382471953728396010413232112805791059819936921069661046,312451216384062315699339651626964389176149674650733401349915734660117528126694739090208612059082087678844742274854329645474910251610385332,39593719909542588390183142310390711,20836472396456212643282187531041900942089845968326619339508383007105313860486186962665249459723867460881961678960653364395923589095767565741960172,413070058462843486075983996831668569194643050389117085535215397869,2964504570595189826518773020590265567387632613461067679522984488748853474634083316,38268560430854502113742612915251771538691544257475723317506196112970663421692010995146290003266699651899825550251963995221455467031545,32453905642401136733859847690497019,230287145397484916180756087738121207378413233170852754879471325428778459458923877675722865446595580,173312598803576951717893799697593730646194334434293344203327747467717565583510328872231745811979348216552998865451276894958889981,4764071055165402177587351141286981024067368909605423548705057005833241180695509694386713159264934135649135874385254235176175774719]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 35715319205019734058838765040693765916241233402940615391065253085364740069073701429040880836449431736670119696099469319637563482133075707771405566973651815796652118622952917011680928192673924060031111382533720377252866886304031059492610098437683106944588733077204906147382288081632676755351996086106256436690063820069524309958842462104287854094950903939597433296117415563944114876931046297324453526854867892683120468331952195265644047173603902818156710599397737915807344062720689779301417780793368582963132383972178570479576044364580926588069820507267472154136557022772766937604968195865411984384614588465374643249742078291724085412557813051491601131471042145415661042977127008782251607571976094192813536891836698091677236339650061191507204856203289472272618834397583491175230979976896985163620190773692818630461259640794455673158200099704481398993818794104486912320428153350271699262598952337904056683222650994614654542611169296335659531584029141206305261524814365246297972191538878699087578795556626218508243226369133766798021174112055488653758189658194266850180564284899074033026715158863793590840517953342796556772367116881294222479063128064662757810841677536955008165964300543605380486020374040743100260743591841091385369705345019834560562966987000188050731548567351400164120247824745294428021862833776755212582014104332781034370698725094826032464988066784416720148357809352000937145611231880113282301967541483262098741652849918871489955112928146360687282729452677815900112371090477238491059086977644694421235963956218085208181040175180662631220127794846211472030116984654828813862966659407782546221810172812106644528181054569989937869962536490834832095086208871922248424148323022215079829605399890288893662660108416371378202792794684358195227473952930699889305676150473379847415862697842454839898325144533915939356971850471869045470744096433760610814542840908512200445045264781583338147100470147612496083966527557263820767704646233063228492840563902320436242000773263981690057170515905449130947864468038573479730659203155902858015616842396269742731034631952893299268903772473741742563885005828508463288936893195970484784599986882325063708133793431787626505667502893985535163921105970320221736350522108214872366638410043777716884630260472007979073315176612032458255611012600713326241201936660617250374370924616695636457353305231793645856563809613930547074945426400362015733168585445116441763129620381658580857629883487726845878173727985032015959990846969251085531084511612713118217143037673169967975049876422260684266165745966223979104969682100850834953716449109139891170395073604934013778996532189723843105887164775976720123551459335012757031432539645981479405797582376018615046743057614014273298143111677040748378901494108496332012517352685814541006686924314684047071035143240937354583690753233923838630787366510452443593518906259484153968184169051640636949144611026220185738347478266732786038266145065751337176247750736141879272)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [313496047049559420199289213235481640459592492192380706207725314756801464019740515961567110291092155230879264780761727865485061984325053550,21156323121999736491741419547151350322234269861199585356071939413445032212961069023192440925903336857713927325422464664710490,8665781239480117227019924354947235523737815211902957320269995557491751552655442873796176501936763314116260348544789854,4626626281302440056482569448413211363973578987059706379724345321205195369412018237771683742171618606065066572429137109930890866015,315253780724700758069764196445020704215714106654295420112295981271405172504500325165607171423365881246919641635335529,66654640231899052671251483391524189026839746491509881887012959058277699999912183667570387674210357055744874051325367790959,6394109367273221811930006754596286277492563006249607134153532932053656400825870344637424841222197934500646060369072196918236746139570701683579268465,21248031043226387400349097322090167316277388983956077476766577915301620091824933736928991199988042401318577224477856794189189909617511303078849960,21248131809966635313344883193477249577089332201640920571342228445228200721278913658924327996500022822136719473622568902869525036591302631391079900,174064695837402217409601215662950198166852366421195478934674835385419491548773068209784843136932066752825192632250397696441316911924684781539114986983,21248115435778579414948726879043823719626790535664100199027045700502544041778612407737544195720602909360760955110951815667295822349340031838170623]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 18215392746200624301361297298083421722171492192423722008087251138917473064345258385354659930150494592110863255277998477639926743585682353984165434870444745004592132609422569313270853695100079958506116343984189315305785445768351798823741627057171156696071489239702045587510386745650204429817881603236172449733589943235373053151831835719979784311845504299568884172573050766680313656220741090437734164903668404248061353420846135211341540467802809907575258197831590127203298825423128053719725633867215244341742398540329073325020242606001174668593750513798928028649642938998720855783870532303361551679181207188119914316569106925992312334260917950802207503351846771852073354622219928099372248712233990987134738547601331438644453166698422725507715737527225141997479913709837565058294338773431147648178143885847515959124021259694138477247532910306373238608194539841200431705471231528831115960168872702313237046167149961476433012877215385686086287669862471442372278767666715709297564949693821938405890044603158274258605227013334251967966283477339420253651132193114861978071140031067640440642535191771765686221561518441281947272162681619685701503977637025369648655457533309572577402914115818004976028543710546929017964619901999812915656070244834201259880013870002706959406360077072271758764283149132055587480487254969376338580907565784626902477420927276648535050413763087902031043457108805176256612628014136145321947515781856473213865062754776992332059521453781909046560636206226755424407785023935745726184915948786052449668457569536898932406364799816222906010286576548611968943260779766573128553294605849818346552459989851047915412625094231969965628835025138975429312650563012602002087532597659438717520502382647465190511285481701966633172381588093114443863592394830742662620931177406554582952277499566039235701344426926221858589316737513062083855881960687699606984270393954570202058993402964342264502643871543218343399677310305828761677651976784606110372604767259449862711295628568301223938480266437783647165562481799489828140539842448255583848572976385967362614387552877274848934429477484258601911887024765128175392623621197729532104113654818473140184545896589743538174976095050738141693788496962335020358326554712713441257076976854948314221112588204827899431092452408450821924564654672147834201756632316760435083801643067953117181286308706603379489831881998054678587715031850098578014227854083610577926964133726225423185151821850285307159497321792168752747785533049995852712272163323117545655571755239016186324907336270702779148424307593241412087919205420498838489526800723806512643166010281639280630768959103756216239027268693690716212246578576013912550432645855805803075689959793909672782613770750040243460856912333715362811908194204079907469505616236587137740768066153536773420711295534703861145)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [203956035328194851039927957527653264573417476030032515944989429605723715911392594113631597330814420453521709834590583826291111365039739743859,173312598803576951717893799697593730646194334434293344201339855790337766415924576240824545216814040822528474779808966645404249717,1419776809398902388472986007122687841453623987685731075706422907826736097807878580582354431140112424847966590008375300007867589963383,564773715979301764707344903370753340328805360886556912675298689866094854692663531601889938620503752347147159270222772415082197,95279608812304862137308785625899489666564814496739401499548917760111565860980768418036944121295553916936683613103151196627349450884357664470,271182714410914497495021633079165595496,2593465234455057818970344030693180192212986829114225937305227447762202696786846618035744275632825074493913345907480599240182262135207697166279,37902568031230342707389692378482391099592195482983623569406099682984996322848880725677584603736905938179596703492958962952369728499656,546034812779717039482892157412127138513510759612281634233477347762049478270299325559237815876998334734942273550685630546161612,313531271048739046472816364929648236216310264588908673996475500526714898995872991676339227695798239190257661057413065763534415570420215807]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 232903246201172295440977975600459414567153390678785607519376563099264840117156060982150084928166271237392153745588033320701214287593793105959742989203878499395023790684174176967023263472103584978798935724875072316244997494557575040665289375307590357398220335751710718781041511112413138614377086736007728045333381689228859288406108546592898495207988139937403033225356787684899661287951848984177460462198661910094549384717855527207690322388365905734026885269059102391552449150537814101415036114371105387693685776762282173521180579896323227506491574123388739776733814978039108244087276858808406321696021447661107921885124875971549364975855384409833479613149611802195714992234974279558976497908933938963262235210129767968592720427090190743528161300632955308090238752089203893901280550936049182982596616802594621930554991368767993437886243998571380541534221498376843383709249528794051519706854494395862746319788545786917674542491593028552342334648458812653297954590557684963602844361662818331956916165146178048390638310852915437376403538644175446373554990235002859687591258730456650863214969657671960914072070409767113394286788827055010543256055662650387195627131474238317801419246862326603539026320113853727589096834865914928514726736054621798242961307701265032318450021890870425106985486549869624433067589436442184260165370279631797437746600713792610280658978154096139147541141318441439182572001962657405241301575503285056941139120638371045335872182321188858691462759351308578381569361701130056232228914316884916460990591384974257873385680595431783533358872727254757511622212429147784231722950879873916684402044628454891100705912236097600867988880595524780484970076589081670778567789949419846897160228933073068726115978209243503399928543031008067897450443048486893413690124600912874431241993322331418530359114855522332483423017453739577842171575998323016258321625162499753463685619917624240040600973109500658078718060453177253915997263152796822689047179541698524570027836731306637268053539923515172259393603616107974222519347288190638407564828348976779478376139543196399512552912837408293701899877488101513471126465863868260165406752980241816170825677712203583010575462261536236705283364796024570960173056259496299515915781222389153605441994756638862249217420036358071491614765356826982492328472552042377872180739646432671337541861174982841222021066239752848076848302778324556189174850406990406950732667354979959964120289729653081567328835833834134369622764587472541195124086572852704733411134320560920791846212518776424038397653943299953974904250064869535830619178354889335157554374901601753511307950920817590245208028628826827528864268181632435353122157655110092152324198522178092697899591378147421220772487426781509243717309523860631383805301347314770265402825389885036367029718028544065356201772612343376250747241208)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1419776809398902388472986007122687841453623987685731075713659802922203626426715411850962228714984981315933096825842535458093907685388,316585111627814675167278324059226097682249368788357658362432281303745882548090403641886634422873174620909134241359132552602161999390027917,66654640231899052671251483758679555390660464319681101387456502933707529044564430722055602376970266092366397846568583672098,570310059717920096723567194075160642415036429119993721726697983821724983351705103940282288131721226299970979454276481260302693,66654640231899052671251483391524183058839477939681640001696470036421686556157318263005998774239979753825104192338542047597,66654640231899052671251483391524185048253855213216744643963205423940784564742271339225038499768857905108625773672534225262,546037717816990058139735821333073581737547922700459279838437545451291814657128676973636943575060830727545813357473896306160102,45037020436505078796698745623069634200302181791050708550212360505301146600470483458986157577500195298569227888401022676218358,546034812779717039482892151943366107618013003207761438947888706798901446932542336190133454973988296186636603484796923408396798,173312598803576951717893799697593730646194334434293346012799930284013749609267183415564186032244606084021603754572899726527672831]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1434004977975873457752605041953128652742986816017340140891546430662636315496719887997161654932633438118477138986589373736419574003708821727308820459791784906325636655744577451374772941971938848739774280598543083580211736885607698952937089319954709064016630921356682287002186939636417730895246381569463256717369265357734525162697813219316930384155287957837432900374590668734128149424889968031489686783618268396462140248022053208590920580220835509357392385080098798289685200829824001303459767692023985482002109110380726062154527619641013890631908409744014829971754022192857263506001012926889563868696559252583194011772799840109708338036267750371103410596961489068698387689028287846753478414843185196001536643459908729314890184795160373565826232509902020785178966497706067121302683057069257761530623436619051058524594494146140944560772855361494502878411039850329381462961895311524227782616733006574019954426452116178041841311468351885525466600349824123337201507543049951946431703820283226081894210607946935265368669316849446982084890445255109221551354493211341664551306536315179690442552560772253916377032521983152555063856161090168339961767984012920658168481612621791159228411487641823669177377886331567094045365809046538956084299429972480938687112585987720568650802782296706185756848063821374362544892351499974248596617268219170777958707181959842664683509406268642065940899017613665426194734102042319755398983556277490708420399101137353586345623117399591962299055501198857129910019237507281142536753569295179893504972549698605875027765111614606989521304040385542538760375548249988819051656547235017383313516869643392814543531436621860033876762994006829814643405138817734281182060017660558399923865009283648232135324374506791662702976492423708652521921371422878918001139648422007253765872730027659155410361024708824318990689000876266130119124465574431280271321572837082217312791452186183379524840795982566644269189928071703977634126361972569835320093542335640304820226423434057624273761947792259542479736523687168466219035200510531474357415700210494794791877436474121283145168949178181137185064896363516843048219268341835556564384388234975937268021393569308123584529705862270698458038202165701806759750029910488548971504227219718722180430186890382303363227241918313923675548966032980395900416636791392205791991029418922904865341217309291845770819733891315093464313335520243314428648878763047871661122220420216743071100959203303163398062862863758953033405092371248508459344406073072163019995506565519980630706754278293859877103117474894855607965878406707841425947439215597033740628701579649323876306927484112386198932359425145568535173174212150753207376377664373702659945133808992297937292776475142546856715999759687086062794933323961709912195077303379336800674328537307780060830226349137678352501572377)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [8136552762682989828033628343691916877299740958329460605202245621571892905401162787556959071799250380070511804577592020,8244908279723074645867395703967311815263710241323240583539103428433568640272780116738348304000183898082730031550935765,18198584230134182473617293336660311010106421975,1272184572344690469675378224019603090964788792313426803,69610105912678209768006109631355755243130899013834013501486261723582636720273264691680299299074270652852232571596893696885,1419776809398902388472986007122687841453623987685731075706422907826736101222621924632708766666782535686935012825993113699832505152381,21038476717207441657508515218627400778261875470602232017954850130367954279576386336162223003453971366137031446153352209569519767861673249082553283,313496047049558345882443699529222876435192047210293754716435644527536301704563694169340184464784200986604076131491266815467044792168461264,3005544026357473566374923560528971338462161,817867193161303162121301176716607020796565594702760908946249790427,313496047049558345882443697875702078411246393005436556606235955195006738496711219903927563868903206913965501363428115354131023133235327965,2568159617429996185064619307712616997883915703912238913629261066362266519069156141393893173170434040518392402970844972397038725549738212570090,4671455130719524012098981951828821170261483003165558024622264941277046722980208127081040657603833687932396188992162977150113264633,313532025344865152648467341589048955053549836680779145768591681819628387912013660491008526258696571048058829736742839282388906524429890557,172346274496401280123477628581371391050544660922036540613576244407266387871503025979438703892317167269591175837970511378211694893038551901775859921919]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1133778831927127468804741332308069399969646570196593935983350950395050634567831448125580241594400580892667665600967112462232021840981857423404850187310514918957600893507115332636684492580523622009593112270562952727081850166287961586822409982062053555020121034714069553487592636068409824105055814699710924865626493843661727685159430568949229092329177887175957781777333487089573784196612010806431268598008102392415910831631951846704318145418614101457472951389362164870533759004154113193398437747330498545314886416966984882793427442485866697023066638749644559766530994450737695506200463600655874278095710213565459039822507074620407742331384422300478754086032408175284668569142079279548185275850988176386051739215874573940337516557513931377973240974746077152768601675659282313341840739344454883385867127853022756660559870134818283244687933753500029657534277623754842455927529832765285373290836031326399327009656627026435863727394107789238350333060565191344069172555088448888715701752652199494112855468104162207900335953654072315751349714659526791264585163423287000896378129889081773674262298952649580402557467999839606058345262487724088215780872901171685991546810605251550523271519709847374094889590702417602289581305720438803620569546680159864253127329305371526039704660823426346362526439043737366636209028827627238295566833784575645673201029502739602959662318418654481886513100802865604560449014368682084831218523929702415997503088012260187278957512834265369393198237780280930512848399405234110517178025842485475082513643946972597788124414927448343685606731317280616838977230808552293256428362039607538251821138877621403437298486776013276014944117618556121021390953193840201956899619324891250750616488351727415955316822110262540376603206239741817268312443866354491272005746477987624148329280923359092430206338323541919020739871151588872879679396653170033853710216943754968871618404717983456829758708408645262234017596886531275061942074193785934511338128693938062858811708288122624198940040150511680882506131936686022663781914943690583899799124787387652237435844606770647173968398715387751987355351501923980784198612965546863019044100171629416041601927214561330944977133087103233056554970699393875466447528070220492236596651886596595507810956018296057256184634292848100059227663853946566556473457617242185889082663673687858777581606648328495616489745380062107778741365659358814986730626554967537250244493891644825213209946441707671226144899536399226422571305440611522686620478680586909041499776173424351710458730448652470493688491146812728265394086299827947921525066998145894714348818711331180939862954019608488063480059841002336623785086105641302957722358984950939454465874147076190011609175292990733233858599199675042355456991658405827609798301551046344571689880905025220995920334496433099859885355842555155809282649563927509869870995835413004801804510617650577715570652159820280)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [8470238502658705573862616464540008106711510000276214856671432731339098861653529789922373639145307009403592935370503647,8416060744138663164945732784402310637729525358779324867503003827908260994217721125331679023044840250397483821883831776,173312598944806058660913515340554455692763623229907844918630304100549488158545027657628088501360537702127077595869419333354632673,1419776809398902388474789834648250151202459685733370653614778658447171710307001160439206375335914125368067391163948732683333243352574,547203734044240822498156897450702335]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 32110873216339780999215695921720588546470338994017229054954388951448996066981297527793937659933347114224455770396510177253462538739904947230345661294995543151878984636495843273903281873018800889465606093381502112851216278293965786547828513326615907627131116257590029915336304236145326330137611129838580404522305818355730155918663518468486592941067592869467461537560514688259752059714254316568443080446298230328349027666562971272431299523314302461514174840474174085923054662072654841885208691281231436846831634144380304058801753352462472582918940709253493076192290891807630109918961369819380055396688341723582782990776163396633762703748803364797978339994214086828700406895284026842343539393660660492890347492804662300545089277099041413942368050889235170664285668129171423779467410812005285416119923601912409615741405203984468934478729727352993826443421731300585247592576798379996067328875265289762763316429718594668206581177519179579857546257678461458819348152474503335730490178723498914669689142929722327970635143605226900500702139317737984279738262455820812835026532864885054554726180885601507688726584695213254234054221170269015911557266490168498000260781503636778750646428615156264071861796228168828756492161337318386856098850391753983368082733629866562724546686905268494414341373650449472384406484665911081348330466955590057202391236343246837443397398704841370878364273585056804350587585209021517300452546155131718706695365264839114160461160151640801503310288207328308439037109216942067774026674208235247909883708044256645610295346592313675169457253452331652952560006853086109101946970306235181809527849612362115844773929248361497547917212350961799496372193224629189296316596403295354716735736733250564773329188354074431481346380110111496896412250099368256880624589957508024499765359117478709770577370308964818765019218669246102633071062087184428718013087514875085030322323842072325486194611947015854540454428194101995208208353810007247027007363452897917488579518861479400293037181252804814228188196523216894546850923706970327777833976588968650727428732263495702589824053712995046258596225286557119127870133922613841050199886975616426092089763412243236808853188278260834982773650064997420845236693677065762563992133947601447006537200060353573346501222065400246608082548392004266123053630034347076251281705623951285252303492273028460930879577933475575633441685578410293802553472319469800575684247264901675021420688771367231705685250340233501646032654558927136234867882576135162692787034454715604850707207403423725936828018033862271271357392861264832095261848284377303504779778745906153172536684119859010823111963440935853890929276077562435505973025760605318065138584802252637264721955453606699468293643675825448285384249261185583987864891657729281073547727474533019539210381906663252917215138341386832355435149086237130977343741060267527542662731214017805700108)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [38483127529870698006563012260626550774798978345868270923033595151359586988796299913090165515300243943124579235690]
def s20 := Replay.carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 363 s19 13824 (Replay.Compact.unpack 363 13824 10773129559482997721180253795102688574913274001326959352041716262653099751680861066491768647233966459021948696861139161805239077108048052641120361960326170803835315785729461766702458964926704430823780526286851811776632707512533373401362389291136466079294592232289534731752338855016814141593806627019233252169117516362542083096837309069685536088329934344861921694055224711659209264670805646392673074940218142197610348564649952341791996280643377824957863227437334737127938093361291281688244996571167076750062491874995060373672355133510867478669575401237592851836733777735301504721297430565118497534896187475108315795581915018910133470924541553232984539824472023763887346348086170367473177864430625392389640734032276445647793568699548844601890562602773981941272050445005740703904845297510428511040453198709160048372176107435191314610148066802137420298057520949784732008166596101031083886174268882190483836439032534718106299777760266616894323855501684789256802220041786141900912015371742416868050422613716349925065583591298503154124570135220171533239238441162890482933244568146872686414221801194950869278350218796532835773153609711265237236511720876925703416501077898783730003921399033892356070080583800865071732464500695735249515640147646220952736826736811737969813317364148074766225911251031979036709016387219922109118126603527779945581950723844493679978344038524338195654380885518947632218175580713890841575047194800780270061546596369958621797549356478661341587646227041355424807690909120448210653287505376823189103802171294459740493856745333926509347760083376976500047989476928637767137100464276607772968120198562218680405077229616759089404706790180372298332879677294280838523793144289766189181387395049308640226054285787953977101534559680841292034214042428832681935751609919279236319690954988685091711453307596654698819252200261269027882748602309348761953925908872613449389006939527655657203690299538194944387551136046914788985881025767655000519473159884012500304625275417270216829534351722592274520865187977448168838962711422646781105525895271878422457975610930876593644490)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 119410592268621897956933829693844280551125644647947533375501226289400024924776 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14186
  rw [show get s20 14186 = 119410592268621897956933829693844280551125644647947533375501226289400024924776 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 119410592268621897956933829693844280551125644647947533375501226289400024924776)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b28 : f 28 = true)
    (b29 : f 29 = false)
    (b32 : f 32 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b67 : f 67 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = true)
    (b86 : f 86 = true)
    (b90 : f 90 = true)
    (b102 : f 102 = true)
    (b112 : f 112 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b128 : f 128 = false)
    : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 258 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 119410592268621897956933829693844280551125644647947533375501226289400024924776 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (119410592268621897956933829693844280551125644647947533375501226289400024924776 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=45 ∨ z.val=53 ∨ z.val=57 ∨ z.val=58 ∨ z.val=64 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=135 ∨ z.val=153 ∨ z.val=155 ∨ z.val=157 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=256 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b22,b26,b28,b29,b32,b49,b51,b61,b64,b65,b67,b76,b77,b78,b86,b90,b102,b112,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have b28 : plus l z d 28 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 28 = true ↔ (∃ i,(z i).2.val=27 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 27 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j13.mpr trivial)
  have b29 : plus l z d 29 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 29 = true ↔ (∃ i,(z i).2.val=28 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 28 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j7.mp (eq.mp a))
  have b32 : plus l z d 32 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 32 = true ↔ (∃ i,(z i).2.val=31 ∧ (z i).1=(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 31 0) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j12.mp (eq.mp a))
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
  have b67 : plus l z d 67 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j15.mpr trivial)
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
  have b78 : plus l z d 78 = true := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 78 = true ↔ (∃ i,(z i).2.val=13 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 13 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact eq.mpr (j14.mpr trivial)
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
  have b128 : plus l z d 128 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 128 = true ↔ (∃ i,(z i).2.val=63 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 63 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j11.mp (eq.mp a))
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b22 b26 b28 b29 b32 b49 b51 b61 b64 b65 b67 b76 b77 b78 b86 b90 b102 b112 b113 b125 b128
