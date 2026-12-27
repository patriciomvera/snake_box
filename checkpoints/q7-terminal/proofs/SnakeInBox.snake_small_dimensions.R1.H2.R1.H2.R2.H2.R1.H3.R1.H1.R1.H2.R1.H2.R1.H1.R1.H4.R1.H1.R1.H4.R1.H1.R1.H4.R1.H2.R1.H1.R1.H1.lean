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

theorem bLLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4211067))) (.fork (.fork (leaf 4522433) (leaf 46734412128261)) (.fork (leaf 4440547) (leaf 4489617)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (.fork (leaf 85214231748627) (leaf 16084282273381965851)) (.fork (leaf 128108474212521) (leaf 56007327))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bothC h 15 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)) (by decide +kernel)),(incC true 23 47 9 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 77] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)) (by decide +kernel)),(monoC true 18 8 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 56628540203047)) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (.fork (leaf 141304224768221) (leaf 62129454243881)) (.fork (leaf 52615184480) (leaf 131407143526599))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (bothC h 51 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)) (by decide +kernel))⟩,⟨(monoC true 28 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 47 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 5 (by decide)),(carry (bothC h 36 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 69826572574799) (leaf 16404059292234702979))) (.fork (.fork (leaf 140200551768223) (leaf 54516201)) (.fork (leaf 132505178595529) (leaf 72018749857795)))) (.fork (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 125908377247941) (leaf 65427854876711))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 41206341687) (leaf 434381398715))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) true) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide)) (by decide +kernel)),(monoC true 10 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 54, 86, 118] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (missingC h 35 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 26 (by decide)) (by decide +kernel)),(incC true 2 4 2 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4292977) (.fork (leaf 1064700371882249584611865772078) (leaf 141304358904001))) (.fork (.fork (leaf 87421576536091) (leaf 59930162339885)) (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072)))) (.fork (.fork (.fork (leaf 56318661) (leaf 113811198713999)) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 66528037642281) (leaf 54225993848)) (.fork (leaf 135804115935383) (leaf 55794309))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 77, 79] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 20 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)) (by decide +kernel)),(incC true 29 59 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)) (by decide +kernel)),(carry (missingC h 59 (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [75, 91, 107, 123] (by decide)) (by decide +kernel)),(monoC true 17 6 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43433863667727) (.fork (leaf 4407735) (leaf 43219853397))) (.fork (.fork (leaf 440421933773) (leaf 4489677)) (.fork (leaf 66528440279127) (leaf 138005018599635)))) (.fork (.fork (leaf 472101184289) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))) (.fork (.fork (leaf 4473219) (leaf 34636831121435)) (.fork (leaf 4538825) (leaf 120409073868827))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)) (by decide +kernel)),(carry (bothC h 41 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 6 13 3 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 27 55 8 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)) (by decide +kernel)),(carry (bothC h 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 4399639))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 58384713)))) (.fork (.fork (.fork (leaf 4440491) (leaf 139105066770555)) (.fork (leaf 4407763) (leaf 124807926014083))) (.fork (.fork (leaf 130307766132963) (leaf 85222285795459)) (.fork (leaf 452503003883) (leaf 601))))) :=
  ⟨⟨⟨(monoC true 22 8 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 81, 49] (by decide)) (by decide +kernel)),(monoC true 12 4 (by decide))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 85, 86] (by decide)) (by decide +kernel)),(endC h 35 true (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 118] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 5 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [19] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 1163737994057491022557568614486))) (.fork (.fork (leaf 67627146567755) (leaf 460020114175)) (.fork (leaf 673) (leaf 54139323)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 89618989211651)) (.fork (leaf 4506029) (leaf 4538837))) (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)) (.fork (leaf 25840603766799) (leaf 1084509830362490931464203583542))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)) (by decide +kernel)),⟨(incC true 24 49 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)) (by decide +kernel)),(incC true 19 38 6 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [55] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 4 (by decide))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [1, 17, 65, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)) (by decide +kernel)),(incC true 16 32 7 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42817151055) (.fork (leaf 53598585) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 106113677910161) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 107213323526147)) (.fork (leaf 4243787) (leaf 102815008776219))) (.fork (.fork (leaf 141304358510783) (leaf 4563499)) (.fork (leaf 54696447) (leaf 132505178579145))))) :=
  ⟨⟨⟨(carry (bothC h 38 (by decide)) (by decide +kernel)),⟨(monoC true 5 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)) (by decide +kernel)),(incC true 26 52 10 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [81, 97, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel))⟩,⟨(monoC true 11 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384681) (.fork (leaf 4489723) (leaf 4374829))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 119311307448517)) (.fork (leaf 51809779796) (leaf 4588005)))) (.fork (.fork (leaf 55450203) (.fork (leaf 42145980485) (leaf 435992208065))) (.fork (.fork (leaf 114912723574861) (leaf 57285435)) (.fork (leaf 4407727) (leaf 141304224686273))))) :=
  ⟨⟨⟨(endC h 19 true (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 2 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 41 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 15 7 (by decide)),⟨(carry (bothC h 33 (by decide)) (by decide +kernel)),(incC true 3 7 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 70, 38] (by decide)) (by decide +kernel)),(monoC true 25 9 (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62125695672337) (.fork (leaf 119311441764505) (leaf 4456857))) (.fork (.fork (leaf 56367819) (leaf 106115691307167)) (.fork (leaf 124801751244899) (leaf 54352341)))) (.fork (.fork (.fork (leaf 4587983) (leaf 62127843418129)) (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333))) (.fork (.fork (leaf 118211661586583) (leaf 15976165094388424707)) (.fork (leaf 128108608430249) (leaf 106115288719541))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 20 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)) (by decide +kernel)),(monoC true 9 6 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 107, 59] (by decide)) (by decide +kernel)),(incC true 30 61 11 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) false) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43756789853) (.fork (leaf 4407775) (leaf 94018647187587))) (.fork (.fork (leaf 139104664330421) (leaf 4571523)) (.fork (leaf 52228882915343) (leaf 4538779)))) (.fork (.fork (.fork (leaf 48453926946) (leaf 129207851573347)) (.fork (leaf 990414902064831194602836918288) (leaf 4374827))) (.fork (.fork (leaf 58384741) (leaf 4571561)) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234))))) :=
  ⟨⟨⟨(carry (bothC h 45 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 16 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 97, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 49 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4571585) (.fork (leaf 49796268086) (leaf 4506083))) (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 40132468775) (leaf 138003407790235)))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 136905372803241)) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 44964896879) (leaf 4588021)) (.fork (leaf 4440533) (leaf 66527500754985))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)) (by decide +kernel)),⟨(carry (missingC h 26 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)) (by decide +kernel)),(monoC true 14 4 (by decide))⟩,⟨(carry (bothC h 18 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [40, 46, 102] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 54 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 55614063) (.fork (leaf 42682916941) (leaf 53565813))) (.fork (.fork (leaf 57465681) (leaf 132503030849709)) (.fork (leaf 67626206978075) (leaf 1267728283084220674326203465856)))) (.fork (.fork (leaf 107211712913411) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 16480603444543774819) (leaf 130307497500845)) (.fork (leaf 56548065) (leaf 4374801))))) :=
  ⟨⟨⟨(monoC true 16 6 (by decide)),⟨(carry (bothC h 37 (by decide)) (by decide +kernel)),(monoC true 5 2 (by decide))⟩⟩,⟨⟨(monoC true 26 9 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 97, 1] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (.fork (leaf 4276601) (leaf 1044890912811712427400822308902))) (.fork (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938)) (.fork (leaf 4243837) (leaf 51407077454)))) (.fork (.fork (.fork (leaf 4473317) (leaf 453979579121)) (.fork (leaf 42334217707533) (leaf 623))) (.fork (.fork (leaf 53205321) (leaf 105014032031895)) (.fork (leaf 1064685864255900868649226977326) (leaf 62125695672361))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 87, 67, 115, 19] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121, 117, 109, 93] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)) (by decide +kernel)),(carry (missingC h 38 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)) (by decide +kernel)),(incC true 15 31 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [30] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 3 2 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4473321) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))) (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 444985893593) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 58203051) (leaf 141304358985951)) (.fork (leaf 457201197817) (leaf 4522423))) (.fork (.fork (leaf 647) (leaf 55528894341157)) (.fork (leaf 4587981) (leaf 136905641205941))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)) (by decide +kernel)),(incC true 20 41 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [25] [22, 37] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 9 19 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 30 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)) (by decide +kernel))⟩,⟨(incC true 17 35 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [42] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106113677861009) (.fork (leaf 57662313) (leaf 575))) (.fork (.fork (leaf 4530727) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219)))) (.fork (.fork (.fork (leaf 48051224604) (leaf 54430859288579)) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064)) (.fork (leaf 58384725) (leaf 4555179))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)) (by decide +kernel)),⟨(monoC true 27 10 (by decide)),(carry (pc (p:=p) (t:=t) fit [6] [] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)) (by decide +kernel)),(incC true 22 44 9 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (missingC h 13 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩,⟨(endC h 41 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 117111747322053))) (.fork (.fork (leaf 61029808365639) (leaf 50601672770)) (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415)))) (.fork (.fork (leaf 4972718) (.fork (leaf 53008689) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 57105189) (leaf 4407767)) (.fork (leaf 128107132035271) (leaf 68727060930605))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)) (by decide +kernel)),(carry (missingC h 32 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (dblC h 22 1 (by decide)) (by decide +kernel)),⟨(monoC true 2 1 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 24 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 116] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 4325729) (leaf 45636067449)) (.fork (leaf 69823216672815) (leaf 443643552467)))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563)) (.fork (leaf 58022805) (leaf 4235779))) (.fork (.fork (leaf 4211071) (leaf 66527500738601)) (.fork (leaf 53823291506) (leaf 641))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) false) (by decide +kernel)),⟨(monoC true 19 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)) (by decide +kernel)),(carry (bothC h 59 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)) (by decide +kernel)),(incC true 8 16 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 10 (by decide)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 56 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [39] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 128106594902153) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 57613155) (leaf 22541129293829)) (.fork (leaf 132503030833297) (leaf 4522497)))) (.fork (.fork (.fork (leaf 4432411) (leaf 4456905)) (.fork (leaf 120406926319643) (leaf 464449839883))) (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 137997098901619) (leaf 4588027))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 27 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 109, 13] (by decide)) (by decide +kernel)),(incC true 22 44 6 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)) (by decide +kernel)),(incC true 11 22 6 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 52212482138) (leaf 56630687948871))) (.fork (.fork (leaf 95117218521101) (leaf 631)) (.fork (leaf 110511187435657) (leaf 437334549187)))) (.fork (.fork (.fork (leaf 121509793800269) (leaf 68727597867061)) (.fork (leaf 141303956250817) (leaf 69826572574823))) (.fork (.fork (leaf 16516663028424859803) (leaf 138004481728715)) (.fork (leaf 4538777) (leaf 124801482776611))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)) (by decide +kernel)),⟨(carry (missingC h 44 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [6, 22, 70, 86] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [34] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)) (by decide +kernel)),(incC true 4 8 2 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 110, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132505178595533) (.fork (leaf 931005867408065628105368862776) (leaf 62127843385361))) (.fork (.fork (leaf 58399683) (leaf 747768376060085868192602570766)) (.fork (leaf 132506789388457) (leaf 655)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 53959077) (leaf 4211023))) (.fork (.fork (leaf 1030033819615609698666218127392) (leaf 473577759523)) (.fork (leaf 583) (leaf 4538827))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 31 11 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [46] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)) (by decide +kernel)),⟨(monoC true 7 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)) (by decide +kernel)),(incC true 28 56 8 (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [10] [] (by decide +kernel)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 48856629288))) (.fork (.fork (leaf 133605897822307) (leaf 55073325)) (.fork (leaf 935920755438411884356153589818) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4424105) (leaf 58384761)) (.fork (leaf 4555177) (leaf 140204713140347))) (.fork (.fork (leaf 4243835) (leaf 4555201)) (.fork (leaf 55530505150469) (leaf 4506001))))) :=
  ⟨⟨⟨(monoC true 23 8 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)) (by decide +kernel)),(carry (missingC h 19 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)) (by decide +kernel)),(monoC true 13 6 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 29] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)) (by decide +kernel)),(endC h 59 true (by decide))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 138003407855771))) (.fork (.fork (leaf 105015105871919) (leaf 4432411)) (.fork (leaf 16079778123998781467) (leaf 101716973658265)))) (.fork (.fork (.fork (leaf 871577492225609516479488393248) (leaf 665)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 69827243729007) (leaf 66527500755017)) (.fork (leaf 52883652708) (leaf 455456154355))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 74, 26] (by decide)) (by decide +kernel)),⟨(carry (pc (p:=p) (t:=t) fit [15] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [105, 125, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 45 13 77 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [51] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(incC true 28 56 10 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 49 (by decide)) (by decide +kernel)),(incC true 16 32 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 635) (.fork (leaf 437603017411) (leaf 68727329169461))) (.fork (.fork (leaf 57449295) (leaf 106114751783085)) (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 132507057627309)) (.fork (leaf 56531679) (leaf 54532587))) (.fork (.fork (leaf 114912858284177) (leaf 4227449)) (.fork (leaf 1044890913106887354177939357734) (leaf 72019286728707))))) :=
  ⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [36] [] (by decide +kernel)) (by decide +kernel)),⟨(incC true 4 8 4 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 26 8 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 73, 1] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(monoC true 21 7 (by decide)),(monoC true 10 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 103915460059181) (.fork (leaf 138004481663099) (leaf 134705007239381))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 55401045)) (.fork (leaf 24740152582149) (leaf 4522421)))) (.fork (.fork (leaf 615) (.fork (leaf 4309361) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 122] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)) (by decide +kernel)),(monoC true 15 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [26] [] (by decide +kernel)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [] [22, 25] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54303183) (.fork (leaf 4407759) (leaf 53331750395977))) (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 141304358985975) (leaf 4325759)))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 54494462076)) (.fork (leaf 4407703) (leaf 457066963705))) (.fork (.fork (leaf 4456887) (leaf 645)) (.fork (leaf 53778831) (leaf 29140078370853))))) :=
  ⟨⟨⟨(monoC true 9 3 (by decide)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)) (by decide +kernel)),(monoC true 30 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 62 0 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)) (by decide +kernel)),(carry (missingC h 61 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)) (by decide +kernel)),(incC true 17 35 6 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 1 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [41] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 6 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4506061) (.fork (leaf 66528440279095) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 138005018599603) (leaf 57645927)) (.fork (leaf 40134925950981) (leaf 68725718556749)))) (.fork (.fork (.fork (leaf 569) (leaf 52229017165851)) (.fork (leaf 4587977) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 46732801122309)) (.fork (leaf 54876693) (leaf 132505178546321))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)) (by decide +kernel)),(monoC true 27 9 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [3] [] (by decide +kernel)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 22 44 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 137997233119347) (.fork (leaf 128104447402121) (leaf 58384717))) (.fork (.fork (leaf 140204578857083) (leaf 124808194449539)) (.fork (leaf 134705812644067) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 55253571) (leaf 53332690001951)) (.fork (leaf 40669405231) (leaf 52822711))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 57088803)) (.fork (leaf 105015105675311) (leaf 66526426865737))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)) (by decide +kernel)),(endC h 37 true (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 14 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 15] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 22 (by decide)) (by decide +kernel)),(incC true 1 2 1 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 8 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 128106595147973) (.fork (leaf 67627146567723) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 443509318355)))) (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 53331750412361) (leaf 4538785))) (.fork (.fork (leaf 58006419) (leaf 4555181)) (.fork (leaf 4587989) (leaf 127008023060679))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) false) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [94, 77, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 58 (by decide)) (by decide +kernel)),(incC true 8 16 4 (by decide +kernel))⟩⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 43432789811215) (.fork (leaf 1084509830362490931464203714614) (leaf 53332690018385))) (.fork (.fork (leaf 639) (leaf 114912455172233)) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727)))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 53332555767885)) (.fork (leaf 955748349207967563039883952259) (leaf 136904835801289))) (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 46843117578) (leaf 448073278175))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (pc (p:=p) (t:=t) fit [38] [] (by decide +kernel)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 4 (by decide)) (by decide +kernel)),(incC true 11 22 5 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4276521) (.fork (leaf 114912724066449) (leaf 4407719))) (.fork (.fork (leaf 4522491) (leaf 1158785629363639204299945443412)) (.fork (leaf 121510330736837) (leaf 51944013910)))) (.fork (.fork (.fork (leaf 454248047345) (leaf 629)) (.fork (leaf 4210999) (leaf 822024830477183337389646970892))) (.fork (.fork (leaf 4456879) (leaf 138004616012003)) (.fork (leaf 4473241) (leaf 461765157637))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 3 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)) (by decide +kernel)),(carry (missingC h 42 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 15 31 7 (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [33] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 6] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [118, 113, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)) (by decide +kernel)),(incC true 20 41 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140200686117039) (.fork (leaf 124802288115811) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 445254361817) (leaf 114912858317001)) (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777)))) (.fork (.fork (.fork (leaf 58383297) (leaf 105015105904687)) (.fork (leaf 96214716899343) (leaf 85214231765019))) (.fork (.fork (leaf 15971660945005240323) (leaf 55958169)) (.fork (leaf 101717107974313) (leaf 653))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 9 19 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 31 10 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 1 65 (by decide) true) (by decide +kernel)),(monoC true 18 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [45] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670)) (.fork (leaf 103915996995637) (leaf 4596271)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 4571547) (leaf 56892171))) (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 55056939) (leaf 137996964552795))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)) (by decide +kernel)),⟨(monoC true 7 3 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 26] (by decide)) (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)) (by decide +kernel)),(monoC true 23 7 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 13 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4596271) (leaf 61029942616163)))) (.fork (.fork (.fork (leaf 4571537) (leaf 103915996749877)) (.fork (leaf 599) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 96218475782191) (leaf 53332287332425)) (.fork (leaf 4210991) (leaf 85218258313243))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [94, 74, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [18] [] (by decide +kernel)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 671)) (.fork (leaf 54122937) (leaf 1143928535577245169356555534414)))) (.fork (.fork (.fork (leaf 53331750412365) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 4473301))) (.fork (.fork (leaf 57731273269289) (leaf 118209782210711)) (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)) (by decide +kernel)),⟨(monoC true 19 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [54] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(monoC true 8 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)) (by decide +kernel)),(incC true 28 56 11 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [79, 91, 107] (by decide)) (by decide +kernel))⟩,⟨(incC true 16 32 6 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 5218380) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 4456945) (leaf 106113677910169)) (.fork (leaf 470758843163) (leaf 106114751766697)))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 89620063739907)) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503))) (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 87421577486363) (leaf 463241732871))))) :=
  ⟨⟨⟨(carry (dblC h 37 0 (by decide)) (by decide +kernel)),⟨(monoC true 5 3 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)) (by decide +kernel))⟩,⟨(incC true 26 52 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 81, 1] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 121 113 49 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 73, 13] (by decide)) (by decide +kernel)),(incC true 21 42 8 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 125909315919971) (.fork (leaf 54680061) (leaf 132505178595473))) (.fork (.fork (leaf 4301323) (leaf 141303956300009)) (.fork (leaf 58384669) (leaf 4407803)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4506085) (leaf 55433817))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 435857973953)) (.fork (leaf 4391281) (leaf 122606218076311))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [49, 50, 113, 114] (by decide)) (by decide +kernel)),⟨(monoC true 11 4 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)) (by decide +kernel))⟩,⟨(endC h 13 true (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 3 (by decide)) (by decide +kernel)),(monoC true 15 6 (by decide))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)) (by decide +kernel)),(incC true 3 7 2 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 851768033450220264447797690392))) (.fork (.fork (leaf 141304224751809) (leaf 119311441764553)) (.fork (leaf 812149115899509319876720771140) (leaf 4506089)))) (.fork (.fork (.fork (leaf 56351433) (leaf 5218911)) (.fork (leaf 113811198828687) (leaf 54335955))) (.fork (.fork (leaf 4506063) (leaf 62128917192781)) (.fork (leaf 476799378221) (leaf 141304358985919))))) :=
  ⟨⟨⟨(monoC true 25 8 (by decide)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 20 7 (by decide)),(carry (pc (p:=p) (t:=t) fit [22, 37] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)) (by decide +kernel)),(monoC true 9 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)) (by decide +kernel))⟩,⟨(incC true 30 61 10 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4522391) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (.fork (leaf 85221614641283) (leaf 440690401997)) (.fork (leaf 136905641074869) (leaf 472369652513)))) (.fork (.fork (.fork (leaf 38655893521) (leaf 99513654550581)) (.fork (leaf 4538755) (leaf 132507191861423))) (.fork (.fork (leaf 4489627) (leaf 127008828055651)) (.fork (leaf 990414902064898750246649135120) (leaf 4571563))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)) (by decide +kernel)),⟨(monoC true 17 8 (by decide)),(carry (bothC h 43 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)) (by decide +kernel)),(incC true 6 13 5 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)) (by decide +kernel)),(incC true 27 55 10 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bothC h 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [30, 58, 90] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 61029808365607) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 4424117)))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 139103053717709)) (.fork (leaf 4227441) (leaf 467805692693))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 66526963769417)) (.fork (leaf 141304358969537) (leaf 26941189365777))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)) (by decide +kernel))⟩,⟨(incC true 14 28 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)) (by decide +kernel)),(incC true 24 49 9 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399)) (.fork (leaf 138001260044443) (leaf 681)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 62128917192783) (leaf 124805778268291))) (.fork (.fork (leaf 475322802985) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)) (by decide +kernel)),⟨(carry (Higher.Glued.phaseV h.ord t d 49 53 61 (by decide) true) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(incC true 19 38 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [59] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 29 59 10 (by decide +kernel)),(carry (conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 17 5 (by decide)),(carry (bothC h 40 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 54428711542787) (.fork (leaf 4424141) (leaf 138005152948451))) (.fork (.fork (leaf 40133315338245) (leaf 68725987057741)) (.fork (leaf 4555265) (leaf 99513654485043)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 4440451)) (.fork (leaf 4473289) (leaf 102814740209691))) (.fork (.fork (leaf 56711925) (leaf 47245819920)) (.fork (leaf 133606032564323) (leaf 4374825))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 26 [25, 58, 90] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 93, 13] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 22 7 (by decide)),(carry (missingC h 7 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 132505178579089) (.fork (leaf 137997098901611) (leaf 141303956185305))) (.fork (.fork (leaf 58384695) (leaf 141304224768245)) (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 42414448713)) (.fork (leaf 110512261177481) (leaf 53401953))) (.fork (.fork (leaf 130305886822477) (leaf 66528306044981)) (.fork (leaf 4243789) (leaf 62129856897103))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 108] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 26 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)) (by decide +kernel)),(carry (bothC h 35 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)) (by decide +kernel)),(monoC true 4 3 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 118, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 138004481728683) (leaf 4571545))) (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (leaf 133)))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 54483429)) (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 62128917192721) (leaf 4522487)) (.fork (leaf 478410187567) (leaf 37933755179011))))) :=
  ⟨⟨⟨(carry (Higher.Glued.phaseV h.ord t d 77 93 125 (by decide) true) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 85] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 21 5 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)) (by decide +kernel)),(carry (orientC (d:=d) (t:=t) ori 1 [] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)) (by decide +kernel)),(monoC true 10 3 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)) (by decide +kernel))⟩,⟨(incC true 31 62 11 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4407751) (.fork (leaf 57730333745223) (leaf 136904835899593))) (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 871577492225609515379708264480) (leaf 57826173)))) (.fork (.fork (leaf 134702322573365) (.fork (leaf 134702322065461) (leaf 466194883345))) (.fork (.fork (leaf 4456897) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 451160662759))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 52] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 7 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(monoC true 28 9 (by decide))⟩⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [89, 122, 26] (by decide)) (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [26, 58, 90, 122] (by decide)) (by decide +kernel)),(incC true 23 47 8 (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)) (by decide +kernel)),(incC true 13 26 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 139105066262651) (.fork (leaf 4522489) (leaf 4456873))) (.fork (.fork (leaf 58384765) (leaf 470624609051)) (.fork (leaf 97318524526737) (leaf 89619526868995)))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463)) (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573))) (.fork (.fork (leaf 463107498759) (leaf 4260217)) (.fork (leaf 58384657) (leaf 72020360470531))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 125, 126] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(endC h 61 true (by decide)),(incC true 26 52 8 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [69, 81, 1] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 21 42 7 (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)) (by decide +kernel))⟩,⟨(endC h 7 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 138004481400955) (.fork (leaf 4440549) (leaf 55417431))) (.fork (.fork (leaf 24740957921293) (leaf 4555189)) (.fork (leaf 41743278143) (leaf 53188935)))) (.fork (.fork (.fork (leaf 4334095) (leaf 57252663)) (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857))) (.fork (.fork (leaf 120406925860891) (leaf 16512123694669062235)) (.fork (leaf 4456937) (leaf 1010224359954776731096469012504))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide)) (by decide +kernel)),(monoC true 15 5 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 30 (by decide)) (by decide +kernel)),(monoC true 3 1 (by decide))⟩⟩⟩,⟨⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)) (by decide +kernel)),(monoC true 25 7 (by decide))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [13, 45, 77, 109] (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 45 61 125 (by decide) true) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 51 1 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 56335047) (.fork (leaf 124801751228515) (leaf 5014111))) (.fork (.fork (leaf 54319569) (leaf 4456911)) (.fork (leaf 62127843418185) (leaf 125906229502117)))) (.fork (.fork (.fork (leaf 476665144109) (leaf 141304358985967)) (.fork (leaf 1124119076801887445271303995462) (leaf 54628696190))) (.fork (.fork (leaf 55810695) (leaf 43354087511)) (.fork (leaf 1183547452611514839356069363806) (leaf 440556167885))))) :=
  ⟨⟨⟨(monoC true 20 6 (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [22] [25] (by decide +kernel)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 9 4 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 30 61 9 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)) (by decide +kernel)),(carry (missingC h 62 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 17 7 (by decide)),(carry (bothC h 42 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107, 127, 79, 47] (by decide)) (by decide +kernel)),(incC true 6 13 4 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 4538829) (leaf 66528440148023))) (.fork (.fork (leaf 139104933028021) (leaf 472235418401)) (.fork (leaf 4440499) (leaf 38521659407)))) (.fork (.fork (leaf 4505987) (.fork (leaf 1134023806189564056888371396682) (leaf 4407707))) (.fork (.fork (leaf 141300197744801) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 137997233119339))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)) (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)) (by decide +kernel)),(incC true 27 55 9 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 24 1 1 (by decide)) (by decide +kernel)),(carry (bothC h 6 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide)) (by decide +kernel))⟩,⟨(monoC true 12 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 58384719) (leaf 140204578791547))) (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 50467438656) (leaf 116008879808643)))) (.fork (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 69825498701903) (leaf 4972590))) (.fork (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176)) (.fork (leaf 467671458581) (leaf 131404458745903))))) :=
  ⟨⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)) (by decide +kernel)),⟨(endC h 38 true (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 31 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(incC true 14 28 6 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [74, 122, 26] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)) (by decide +kernel)),(carry (dblC h 22 0 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)) (by decide +kernel))⟩,⟨(incC true 24 49 8 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 141304358969585) (.fork (leaf 26941189365801) (leaf 62129722662957))) (.fork (.fork (leaf 16404006515675783203) (leaf 48933703852041)) (.fork (leaf 460154348287) (leaf 138001528610971)))) (.fork (.fork (.fork (leaf 679) (leaf 54155709)) (.fork (leaf 62127843434569) (leaf 4571565))) (.fork (.fork (leaf 4465183) (leaf 945862961526514563876414799934)) (.fork (leaf 66527500738633) (leaf 53689057392))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (Higher.Glued.phaseV h.ord t d 17 49 113 (by decide) true) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)) (by decide +kernel))⟩,⟨(incC true 19 38 7 (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (pc (p:=p) (t:=t) fit [58] [] (by decide +kernel)) (by decide +kernel)),(monoC true 8 5 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)) (by decide +kernel)),(carry (missingC h 55 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 455858856691) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 4407683) (leaf 16476112489837125755)) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 137997233135739) (leaf 95118829920301))))) :=
  ⟨⟨⟨(incC true 16 32 8 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bothC h 39 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 70] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)) (by decide +kernel)),(carry (Higher.Glued.phaseV h.ord t d 121 125 61 (by decide) true) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [73, 93, 13] (by decide)) (by decide +kernel)),(monoC true 22 6 (by decide))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide)) (by decide +kernel)),(monoC true 11 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))) (.fork (.fork (leaf 100615985504407) (leaf 42280214599)) (.fork (leaf 4440541) (leaf 92919001391241)))) (.fork (.fork (leaf 53385567) (.fork (leaf 53332555735117) (leaf 138004750229731))) (.fork (.fork (leaf 4522393) (leaf 124801482776643)) (.fork (leaf 931005867666333557035696324664) (leaf 53331750363153))))) :=
  ⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 4 (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)) (by decide +kernel)),(carry (bothC h 34 (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(monoC true 4 2 (by decide)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 478275953455) (.fork (leaf 119311441666247) (leaf 132506789388489))) (.fork (.fork (leaf 55974555) (leaf 101717107974297)) (.fork (leaf 43891023967) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (leaf 57809787) (leaf 39058595863)) (.fork (leaf 140203773255855) (leaf 466060649233))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168))))) :=
  ⟨⟨⟨(incC true 31 62 10 (by decide +kernel)),⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 18 6 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)) (by decide +kernel))⟩,⟨(carry (bothC h 46 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 28 8 (by decide)),(carry (bothC h 10 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)) (by decide +kernel)),(incC true 23 47 7 (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 451026428647) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 4407723) (leaf 139105067032699)) (.fork (leaf 119311441764563) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 50064736314)) (.fork (leaf 85222151577731) (leaf 55237185))) (.fork (.fork (leaf 4276489) (leaf 40266702889)) (.fork (leaf 911196409186092210183895384112) (leaf 57072417))))) :=
  ⟨⟨⟨(incC true 13 26 5 (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)) (by decide +kernel)),(endC h 55 true (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)) (by decide +kernel))⟩,⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)) (by decide +kernel)),(carry (missingC h 28 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)) (by decide +kernel)),(monoC true 14 5 (by decide))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)) (by decide +kernel)),(carry (bothC h 19 (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)) (by decide +kernel)),(monoC true 24 7 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 136904835670185) (leaf 88520954912905))) (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 57990033) (leaf 4522453)))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 66528037642341)) (.fork (leaf 53286355050) (leaf 127008828350631))) (.fork (.fork (leaf 55630449) (leaf 1084509830141125496230477217846)) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 19 6 (by decide)),(carry (bothC h 55 (by decide)) (by decide +kernel))⟩,⟨(monoC true 29 8 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 52 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 16 7 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 97318390276241) (.fork (leaf 1267728283084220674327277469824) (leaf 119311307448473))) (.fork (.fork (leaf 107212249784323) (leaf 4211019)) (.fork (leaf 87421577420827) (leaf 46574649350)))) (.fork (.fork (leaf 447939044063) (.fork (leaf 4227369) (leaf 4325753))) (.fork (.fork (leaf 4440571) (leaf 114912724066501)) (.fork (leaf 4555237) (leaf 454113813233))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 65 [73, 97, 1] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide)) (by decide +kernel)),(carry (missingC h 2 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨(incC true 11 22 4 (by decide +kernel)),⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 60 1 1 (by decide)) (by decide +kernel)),(carry (cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 49 1 4 (by decide)) (by decide +kernel)),(incC true 15 31 6 (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 767577834835439091427274276902) (leaf 130306155323469))) (.fork (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)) (.fork (leaf 985462537371051437238592258062) (leaf 445120127705)))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 58219437)) (.fork (leaf 105015105904783) (leaf 53332287348821))) (.fork (.fork (leaf 4538775) (leaf 457335431929)) (.fork (leaf 4571575) (leaf 649))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [104, 118, 38] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(incC true 20 41 7 (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)) (by decide +kernel))⟩,⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)) (by decide +kernel)),(incC true 9 19 5 (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)) (by decide +kernel)),(monoC true 30 11 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 10 1 4 (by decide)) (by decide +kernel)),(incC true 17 35 8 (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 26 1 5 (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [43] [] (by decide +kernel)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 30239724216359) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 139104664461493) (leaf 577)) (.fork (leaf 4563499) (leaf 112706183602251)))) (.fork (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 46734412161093) (leaf 133606435217507))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 55040553)) (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [7] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 102] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)) (by decide +kernel)),(monoC true 23 6 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [117, 121, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)) (by decide +kernel)),(monoC true 13 4 (by decide))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [57, 45, 125] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 58384737) (.fork (leaf 97318390292525) (leaf 138005018534011))) (.fork (.fork (leaf 97318389293101) (leaf 125908377215173)) (.fork (leaf 65427854876743) (leaf 4440501)))) (.fork (.fork (.fork (leaf 4260209) (leaf 1064700371882249584611597336622)) (.fork (leaf 62125695688749) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 26940249612297)) (.fork (leaf 106115557138605) (leaf 69823216607263))))) :=
  ⟨⟨⟨(endC h 47 true (by decide)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 86, 88] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 443777786579) (.fork (leaf 53331750412305) (leaf 124806046703747))) (.fork (.fork (leaf 58039191) (leaf 66528037642313)) (.fork (leaf 643) (leaf 53762445)))) (.fork (.fork (.fork (leaf 4440525) (leaf 69827109511223)) (.fork (leaf 138005287166179) (leaf 57629541))) (.fork (.fork (leaf 4465183) (leaf 18144022454287)) (.fork (leaf 4506057) (leaf 120406926254107))))) :=
  ⟨⟨⟨(incC true 8 16 6 (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 29 11 (by decide)),(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)) (by decide +kernel))⟩,⟨(carry (pc (p:=p) (t:=t) fit [40] [] (by decide +kernel)) (by decide +kernel)),(monoC true 6 3 (by decide))⟩⟩⟩,⟨⟨⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)) (by decide +kernel)),(monoC true 27 8 (by decide))⟩⟩,⟨⟨(carry (conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 77 [69, 109, 13] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 464584073995) (.fork (leaf 47380054034) (leaf 125909316690019))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)) (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 633)) (.fork (leaf 110512261243017) (leaf 437468783299))) (.fork (.fork (leaf 112713163448397) (leaf 66528305913909)) (.fork (leaf 57432909) (leaf 4276569))))) :=
  ⟨⟨⟨(incC true 22 44 7 (by decide +kernel)),⟨(carry (missingC h 8 (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 113 [114, 97, 49] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide)) (by decide +kernel)),(carry (pc (p:=p) (t:=t) fit [35] [] (by decide +kernel)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)) (by decide +kernel)),(incC true 4 8 3 (by decide +kernel))⟩⟩,⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 102 [98, 70, 38] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)) (by decide +kernel))⟩,⟨(monoC true 26 7 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 119311441666201) (leaf 51129505521691))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)) (.fork (leaf 16408563441617887363) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 56515293) (leaf 4407695)) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 7129) (leaf 105015105872015)) (.fork (leaf 48933166964745) (leaf 136904835899561))))) :=
  ⟨⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 89, 90] (by decide)) (by decide +kernel)),⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)) (by decide +kernel))⟩,⟨(carry (Higher.Glued.phaseV h.ord t d 113 97 65 (by decide) false) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 21 6 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)) (by decide +kernel))⟩,⟨(monoC true 10 4 (by decide)),(carry (low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(limitC h true),(carry (up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)) (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)) (by decide +kernel))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 871577492225609516479219892256) (leaf 33538661785629))) (.fork (.fork (leaf 53975463) (leaf 473711993635)) (.fork (leaf 103916265447477) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4473257) (leaf 58384767))))) :=
  ⟨⟨⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)) (by decide +kernel)),⟨(carry (low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)) (by decide +kernel))⟩⟩,⟨⟨(monoC true 7 5 (by decide)),(incC true 28 56 9 (by decide +kernel))⟩,⟨(carry (up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 26] (by decide)) (by decide +kernel)),(carry (up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)) (by decide +kernel))⟩⟩⟩,⟨⟨⟨(monoC true 23 9 (by decide)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)) (by decide +kernel))⟩,⟨(carry (missingC h 22 (by decide)) (by decide +kernel)),(carry (bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)) (by decide +kernel))⟩⟩,⟨⟨(carry (cycle h (total t) (fun {_ _} b => beforeF b) [61, 63, 125, 127] (by decide)) (by decide +kernel)),(carry (low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)) (by decide +kernel))⟩,⟨(carry (bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)) (by decide +kernel)),(endC h 62 true (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4588025) (leaf 4211067))) (.fork (.fork (leaf 4522433) (leaf 46734412128261)) (.fork (leaf 4440547) (leaf 4489617)))) (.fork (.fork (leaf 39729766433) (.fork (leaf 138003676356763) (leaf 466329117457))) (.fork (.fork (leaf 85214231748627) (leaf 16084282273381965851)) (.fork (leaf 128108474212521) (leaf 56007327))))) (.fork (.fork (.fork (leaf 136902151184565) (.fork (leaf 871577492225609516479488327712) (leaf 44562194537))) (.fork (.fork (leaf 68723570810925) (leaf 56628540203047)) (.fork (leaf 57842559) (leaf 130303738880045)))) (.fork (.fork (.fork (leaf 141304224768221) (leaf 62129454243881)) (.fork (leaf 52615184480) (leaf 131407143526599))) (.fork (.fork (leaf 55597677) (leaf 42548682827)) (.fork (leaf 1228109365533442170262822191216) (leaf 97318524526761)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 69826572574799) (leaf 16404059292234702979))) (.fork (.fork (leaf 140200551768223) (leaf 54516201)) (.fork (leaf 132505178595529) (leaf 72018749857795)))) (.fork (.fork (.fork (leaf 138005018271867) (leaf 130303738617901)) (.fork (leaf 125908377247941) (leaf 65427854876711))) (.fork (.fork (leaf 51004375112) (leaf 1198399711211152762293703704676)) (.fork (leaf 41206341687) (leaf 434381398715))))) (.fork (.fork (.fork (leaf 4292977) (.fork (leaf 1064700371882249584611865772078) (leaf 141304358904001))) (.fork (.fork (leaf 87421576536091) (leaf 59930162339885)) (.fork (leaf 141303956250857) (leaf 1010224360840220446634527490072)))) (.fork (.fork (.fork (leaf 56318661) (leaf 113811198713999)) (.fork (leaf 124806583574659) (leaf 475457037097))) (.fork (.fork (leaf 66528037642281) (leaf 54225993848)) (.fork (leaf 135804115935383) (leaf 55794309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863667727) (.fork (leaf 4407735) (leaf 43219853397))) (.fork (.fork (leaf 440421933773) (leaf 4489677)) (.fork (leaf 66528440279127) (leaf 138005018599635)))) (.fork (.fork (leaf 472101184289) (.fork (leaf 1074605100974805312646807699506) (leaf 38118957065))) (.fork (.fork (leaf 4473219) (leaf 34636831121435)) (.fork (leaf 4538825) (leaf 120409073868827))))) (.fork (.fork (.fork (leaf 56728311) (.fork (leaf 46732801187861) (leaf 4399639))) (.fork (.fork (leaf 125909316427875) (leaf 54860307)) (.fork (leaf 95119231787051) (leaf 58384713)))) (.fork (.fork (.fork (leaf 4440491) (leaf 139105066770555)) (.fork (leaf 4407763) (leaf 124807926014083))) (.fork (.fork (leaf 130307766132963) (leaf 85222285795459)) (.fork (leaf 452503003883) (leaf 601)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (.fork (leaf 467537224469) (leaf 1163737994057491022557568614486))) (.fork (.fork (leaf 67627146567755) (leaf 460020114175)) (.fork (leaf 673) (leaf 54139323)))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 89618989211651)) (.fork (leaf 4506029) (leaf 4538837))) (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 455724622579)) (.fork (leaf 25840603766799) (leaf 1084509830362490931464203583542))))) (.fork (.fork (.fork (leaf 42817151055) (.fork (leaf 53598585) (leaf 1138971334737397541162416439372))) (.fork (.fork (leaf 106113677910161) (leaf 470893077275)) (.fork (leaf 132503030833321) (leaf 67626072629275)))) (.fork (.fork (.fork (leaf 136903762026649) (leaf 107213323526147)) (.fork (leaf 4243787) (leaf 102815008776219))) (.fork (.fork (leaf 141304358510783) (leaf 4563499)) (.fork (leaf 54696447) (leaf 132505178579145)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 58384681) (.fork (leaf 4489723) (leaf 4374829))) (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 119311307448517)) (.fork (leaf 51809779796) (leaf 4588005)))) (.fork (.fork (leaf 55450203) (.fork (leaf 42145980485) (leaf 435992208065))) (.fork (.fork (leaf 114912723574861) (leaf 57285435)) (.fork (leaf 4407727) (leaf 141304224686273))))) (.fork (.fork (.fork (leaf 62125695672337) (.fork (leaf 119311441764505) (leaf 4456857))) (.fork (.fork (leaf 56367819) (leaf 106115691307167)) (.fork (leaf 124801751244899) (leaf 54352341)))) (.fork (.fork (.fork (leaf 4587983) (leaf 62127843418129)) (.fork (leaf 1242968575382764907675556429942) (leaf 476933612333))) (.fork (.fork (leaf 118211661586583) (leaf 15976165094388424707)) (.fork (leaf 128108608430249) (leaf 106115288719541)))))) (.fork (.fork (.fork (.fork (leaf 43756789853) (.fork (leaf 4407775) (leaf 94018647187587))) (.fork (.fork (leaf 139104664330421) (leaf 4571523)) (.fork (leaf 52228882915343) (leaf 4538779)))) (.fork (.fork (.fork (leaf 48453926946) (leaf 129207851573347)) (.fork (leaf 990414902064831194602836918288) (leaf 4374827))) (.fork (.fork (leaf 58384741) (leaf 4571561)) (.fork (leaf 139105067229307) (leaf 1153833264669805403740172337234))))) (.fork (.fork (.fork (leaf 4571585) (.fork (leaf 49796268086) (leaf 4506083))) (.fork (.fork (leaf 4538769) (leaf 55220799)) (.fork (leaf 40132468775) (leaf 138003407790235)))) (.fork (.fork (.fork (leaf 112706183635021) (leaf 136905372803241)) (.fork (leaf 136901614280873) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 44964896879) (leaf 4588021)) (.fork (leaf 4440533) (leaf 66527500754985))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55614063) (.fork (leaf 42682916941) (leaf 53565813))) (.fork (.fork (leaf 57465681) (leaf 132503030849709)) (.fork (leaf 67626206978075) (leaf 1267728283084220674326203465856)))) (.fork (.fork (leaf 107211712913411) (.fork (leaf 703197093815532109814848192524) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 16480603444543774819) (leaf 130307497500845)) (.fork (leaf 56548065) (leaf 4374801))))) (.fork (.fork (.fork (leaf 732911281978543932467369525284) (.fork (leaf 4276601) (leaf 1044890912811712427400822308902))) (.fork (.fork (leaf 72022507954179) (leaf 1252872095844639916863203786938)) (.fork (leaf 4243837) (leaf 51407077454)))) (.fork (.fork (.fork (leaf 4473317) (leaf 453979579121)) (.fork (leaf 42334217707533) (leaf 623))) (.fork (.fork (leaf 53205321) (leaf 105014032031895)) (.fork (leaf 1064685864255900868649226977326) (leaf 62125695672361)))))) (.fork (.fork (.fork (.fork (leaf 4473321) (.fork (leaf 1010214688548219814063071363096) (leaf 461496689413))) (.fork (.fork (leaf 106115691372719) (leaf 42686259806)) (.fork (leaf 444985893593) (leaf 100617059377319)))) (.fork (.fork (.fork (leaf 58203051) (leaf 141304358985951)) (.fork (leaf 457201197817) (leaf 4522423))) (.fork (.fork (leaf 647) (leaf 55528894341157)) (.fork (leaf 4587981) (leaf 136905641205941))))) (.fork (.fork (.fork (leaf 106113677861009) (.fork (leaf 57662313) (leaf 575))) (.fork (.fork (leaf 4530727) (leaf 140203907735727)) (.fork (leaf 4440475) (leaf 464852542219)))) (.fork (.fork (.fork (leaf 48051224604) (leaf 54430859288579)) (.fork (leaf 127008828317795) (leaf 990414902064898750246514917392))) (.fork (.fork (leaf 137997233119323) (leaf 1049843277800734667185862017064)) (.fork (leaf 58384725) (leaf 4555179))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578660475) (.fork (leaf 95115071037453) (leaf 117111747322053))) (.fork (.fork (leaf 61029808365639) (leaf 50601672770)) (.fork (leaf 1079557465668652625655670014100) (leaf 53332689936415)))) (.fork (.fork (leaf 4972718) (.fork (leaf 53008689) (leaf 911196409186092210184164016208))) (.fork (.fork (leaf 57105189) (leaf 4407767)) (.fork (leaf 128107132035271) (leaf 68727060930605))))) (.fork (.fork (.fork (leaf 15940171481205268579) (.fork (leaf 56187573) (leaf 138001260109979))) (.fork (.fork (leaf 4325729) (leaf 45636067449)) (.fork (leaf 69823216672815) (leaf 443643552467)))) (.fork (.fork (.fork (leaf 1143928535577249675705230868558) (leaf 124805644050563)) (.fork (leaf 58022805) (leaf 4235779))) (.fork (.fork (leaf 4211071) (leaf 66527500738601)) (.fork (leaf 53823291506) (leaf 641)))))) (.fork (.fork (.fork (.fork (leaf 128106594902153) (.fork (leaf 69827109511271) (leaf 4588017))) (.fork (.fork (leaf 57613155) (leaf 22541129293829)) (.fork (leaf 132503030833297) (leaf 4522497)))) (.fork (.fork (.fork (leaf 4432411) (leaf 4456905)) (.fork (leaf 120406926319643) (leaf 464449839883))) (.fork (.fork (leaf 129207986053219) (leaf 448207512287)) (.fork (leaf 137997098901619) (leaf 4588027))))) (.fork (.fork (.fork (leaf 1158785629363652716749034520660) (.fork (leaf 52212482138) (leaf 56630687948871))) (.fork (.fork (leaf 95117218521101) (leaf 631)) (.fork (leaf 110511187435657) (leaf 437334549187)))) (.fork (.fork (.fork (leaf 121509793800269) (leaf 68727597867061)) (.fork (leaf 141303956250817) (leaf 69826572574823))) (.fork (.fork (leaf 16516663028424859803) (leaf 138004481728715)) (.fork (leaf 4538777) (leaf 124801482776611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595533) (.fork (leaf 931005867408065628105368862776) (leaf 62127843385361))) (.fork (.fork (leaf 58399683) (leaf 747768376060085868192602570766)) (.fork (leaf 132506789388457) (leaf 655)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 53959077) (leaf 4211023))) (.fork (.fork (leaf 1030033819615609698666218127392) (leaf 473577759523)) (.fork (leaf 583) (leaf 4538827))))) (.fork (.fork (.fork (leaf 56908557) (.fork (leaf 4424129) (leaf 48856629288))) (.fork (.fork (leaf 133605897822307) (leaf 55073325)) (.fork (leaf 935920755438411884356153589818) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4424105) (leaf 58384761)) (.fork (leaf 4555177) (leaf 140204713140347))) (.fork (.fork (leaf 4243835) (leaf 4555201)) (.fork (leaf 55530505150469) (leaf 4506001)))))) (.fork (.fork (.fork (.fork (leaf 101716973494325) (.fork (leaf 593) (leaf 138003407855771))) (.fork (.fork (leaf 105015105871919) (leaf 4432411)) (.fork (leaf 16079778123998781467) (leaf 101716973658265)))) (.fork (.fork (.fork (leaf 871577492225609516479488393248) (leaf 665)) (.fork (leaf 473846227747) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 69827243729007) (leaf 66527500755017)) (.fork (leaf 52883652708) (leaf 455456154355))))) (.fork (.fork (.fork (leaf 635) (.fork (leaf 437603017411) (leaf 68727329169461))) (.fork (.fork (leaf 57449295) (leaf 106114751783085)) (.fork (leaf 80823433846787) (leaf 1129071441495703231432567619656)))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 132507057627309)) (.fork (leaf 56531679) (leaf 54532587))) (.fork (.fork (leaf 114912858284177) (leaf 4227449)) (.fork (leaf 1044890913106887354177939357734) (leaf 72019286728707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915460059181) (.fork (leaf 138004481663099) (leaf 134705007239381))) (.fork (.fork (leaf 940910596906454227163330347068) (leaf 55401045)) (.fork (leaf 24740152582149) (leaf 4522421)))) (.fork (.fork (leaf 615) (.fork (leaf 4309361) (leaf 68726792233005))) (.fork (.fork (leaf 16516627844052246619) (leaf 139100905971885)) (.fork (leaf 124801482793059) (leaf 5014110))))) (.fork (.fork (.fork (leaf 54303183) (.fork (leaf 4407759) (leaf 53331750395977))) (.fork (.fork (leaf 99517413531813) (leaf 58186665)) (.fork (leaf 141304358985975) (leaf 4325759)))) (.fork (.fork (.fork (leaf 62129453998121) (leaf 54494462076)) (.fork (leaf 4407703) (leaf 457066963705))) (.fork (.fork (leaf 4456887) (leaf 645)) (.fork (leaf 53778831) (leaf 29140078370853)))))) (.fork (.fork (.fork (.fork (leaf 4506061) (.fork (leaf 66528440279095) (leaf 827006209981051255601953816590))) (.fork (.fork (leaf 138005018599603) (leaf 57645927)) (.fork (leaf 40134925950981) (leaf 68725718556749)))) (.fork (.fork (.fork (leaf 569) (leaf 52229017165851)) (.fork (leaf 4587977) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 464718308107) (leaf 46732801122309)) (.fork (leaf 54876693) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 137997233119347) (.fork (leaf 128104447402121) (leaf 58384717))) (.fork (.fork (leaf 140204578857083) (leaf 124808194449539)) (.fork (leaf 134705812644067) (leaf 98416693764227)))) (.fork (.fork (.fork (leaf 55253571) (leaf 53332690001951)) (.fork (leaf 40669405231) (leaf 52822711))) (.fork (.fork (leaf 911196408632676376074215096368) (leaf 57088803)) (.fork (leaf 105015105675311) (leaf 66526426865737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128106595147973) (.fork (leaf 67627146567723) (leaf 16408510665058967587))) (.fork (.fork (leaf 56171187) (leaf 138001394393243)) (.fork (leaf 45501833335) (leaf 443509318355)))) (.fork (.fork (leaf 1143928535060736335292688089166) (.fork (leaf 53331750412361) (leaf 4538785))) (.fork (.fork (leaf 58006419) (leaf 4555181)) (.fork (leaf 4587989) (leaf 127008023060679))))) (.fork (.fork (.fork (leaf 43432789811215) (.fork (leaf 1084509830362490931464203714614) (leaf 53332690018385))) (.fork (.fork (leaf 639) (leaf 114912455172233)) (.fork (leaf 1138976170883411369896697167948) (leaf 4530727)))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 53332555767885)) (.fork (leaf 955748349207967563039883952259) (leaf 136904835801289))) (.fork (.fork (leaf 16480616639220310139) (leaf 120407194820635)) (.fork (leaf 46843117578) (leaf 448073278175)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (.fork (leaf 114912724066449) (leaf 4407719))) (.fork (.fork (leaf 4522491) (leaf 1158785629363639204299945443412)) (.fork (leaf 121510330736837) (leaf 51944013910)))) (.fork (.fork (.fork (leaf 454248047345) (leaf 629)) (.fork (leaf 4210999) (leaf 822024830477183337389646970892))) (.fork (.fork (leaf 4456879) (leaf 138004616012003)) (.fork (leaf 4473241) (leaf 461765157637))))) (.fork (.fork (.fork (leaf 140200686117039) (.fork (leaf 124802288115811) (leaf 985462536780692576485103419406))) (.fork (.fork (leaf 445254361817) (leaf 114912858317001)) (.fork (leaf 931005867666333555936184696888) (leaf 62128917192777)))) (.fork (.fork (.fork (leaf 58383297) (leaf 105015105904687)) (.fork (leaf 96214716899343) (leaf 85214231765019))) (.fork (.fork (leaf 15971660945005240323) (leaf 55958169)) (.fork (leaf 101717107974313) (leaf 653)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 53942691) (leaf 56628003282983))) (.fork (.fork (leaf 134705544077493) (leaf 653673446877058986333161201670)) (.fork (leaf 103915996995637) (leaf 4596271)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 4571547) (leaf 56892171))) (.fork (.fork (leaf 42336097181701) (leaf 129207851311203)) (.fork (leaf 55056939) (leaf 137996964552795))))) (.fork (.fork (.fork (leaf 4456953) (.fork (leaf 1049843277800734667185996464168) (leaf 1054795642494563965795006758954))) (.fork (.fork (leaf 139105067163771) (leaf 95115071070253)) (.fork (leaf 4596271) (leaf 61029942616163)))) (.fork (.fork (.fork (leaf 4571537) (leaf 103915996749877)) (.fork (leaf 599) (leaf 911196409186092209084383756336))) (.fork (.fork (leaf 96218475782191) (leaf 53332287332425)) (.fork (leaf 4210991) (leaf 85218258313243)))))) (.fork (.fork (.fork (.fork (leaf 132506789159081) (.fork (leaf 56138415) (leaf 136901614280857))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 671)) (.fork (leaf 54122937) (leaf 1143928535577245169356555534414)))) (.fork (.fork (.fork (leaf 53331750412365) (leaf 473980461859)) (.fork (leaf 4440493) (leaf 4473301))) (.fork (.fork (leaf 57731273269289) (leaf 118209782210711)) (.fork (leaf 455590388467) (leaf 1084509830362490931463398277174))))) (.fork (.fork (.fork (leaf 5218380) (.fork (leaf 53582199) (leaf 1138976170883411369896696709196))) (.fork (.fork (leaf 4456945) (leaf 106113677910169)) (.fork (leaf 470758843163) (leaf 106114751766697)))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 89620063739907)) (.fork (leaf 1129071441495734758279361364040) (leaf 69826438291503))) (.fork (.fork (leaf 16476099295160590435) (leaf 139104127393965)) (.fork (leaf 87421577486363) (leaf 463241732871))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125909315919971) (.fork (leaf 54680061) (leaf 132505178595473))) (.fork (.fork (leaf 4301323) (leaf 141303956300009)) (.fork (leaf 58384669) (leaf 4407803)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4506085) (leaf 55433817))) (.fork (.fork (leaf 1178595087991454503742496538716) (leaf 435857973953)) (.fork (leaf 4391281) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 57269049) (.fork (leaf 1064700371882249584611865968782) (leaf 851768033450220264447797690392))) (.fork (.fork (leaf 141304224751809) (leaf 119311441764553)) (.fork (leaf 812149115899509319876720771140) (leaf 4506089)))) (.fork (.fork (.fork (leaf 56351433) (leaf 5218911)) (.fork (leaf 113811198828687) (leaf 54335955))) (.fork (.fork (leaf 4506063) (leaf 62128917192781)) (.fork (leaf 476799378221) (leaf 141304358985919)))))) (.fork (.fork (.fork (.fork (leaf 4522391) (.fork (leaf 55827081) (leaf 43488321625))) (.fork (.fork (leaf 85221614641283) (leaf 440690401997)) (.fork (leaf 136905641074869) (leaf 472369652513)))) (.fork (.fork (.fork (leaf 38655893521) (leaf 99513654550581)) (.fork (leaf 4538755) (leaf 132507191861423))) (.fork (.fork (leaf 4489627) (leaf 127008828055651)) (.fork (leaf 990414902064898750246649135120) (leaf 4571563))))) (.fork (.fork (.fork (leaf 140204578398331) (.fork (leaf 742796666782183246296282071052) (leaf 125907840344261))) (.fork (.fork (leaf 61029808365607) (leaf 117110136316053)) (.fork (leaf 452771472107) (leaf 4424117)))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 139103053717709)) (.fork (leaf 4227441) (leaf 467805692693))) (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 66526963769417)) (.fork (leaf 141304358969537) (leaf 26941189365777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (.fork (leaf 15935667331822084195) (leaf 1208304440598833875863278518376))) (.fork (.fork (leaf 1010224360840251973481186525208) (leaf 460288582399)) (.fork (leaf 138001260044443) (leaf 681)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 62128917192783) (leaf 124805778268291))) (.fork (.fork (leaf 475322802985) (leaf 4235779)) (.fork (leaf 55777923) (leaf 43085619283))))) (.fork (.fork (.fork (leaf 54428711542787) (.fork (leaf 4424141) (leaf 138005152948451))) (.fork (.fork (leaf 40133315338245) (leaf 68725987057741)) (.fork (leaf 4555265) (leaf 99513654485043)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 4440451)) (.fork (leaf 4473289) (leaf 102814740209691))) (.fork (.fork (leaf 56711925) (leaf 47245819920)) (.fork (leaf 133606032564323) (leaf 4374825)))))) (.fork (.fork (.fork (.fork (leaf 132505178579089) (.fork (leaf 137997098901611) (leaf 141303956185305))) (.fork (.fork (leaf 58384695) (leaf 141304224768245)) (.fork (leaf 1158778375661147563935220793428) (leaf 66528037642343)))) (.fork (.fork (.fork (leaf 128108608643239) (leaf 42414448713)) (.fork (leaf 110512261177481) (leaf 53401953))) (.fork (.fork (leaf 130305886822477) (leaf 66528306044981)) (.fork (leaf 4243789) (leaf 62129856897103))))) (.fork (.fork (.fork (leaf 16512158879041675419) (.fork (leaf 138004481728683) (leaf 4571545))) (.fork (.fork (leaf 56498907) (leaf 140200551833775)) (.fork (leaf 124802288148579) (leaf 133)))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 54483429)) (.fork (leaf 114912858316945) (leaf 931005867666333557036501631032))) (.fork (.fork (leaf 62128917192721) (leaf 4522487)) (.fork (leaf 478410187567) (leaf 37933755179011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407751) (.fork (leaf 57730333745223) (leaf 136904835899593))) (.fork (.fork (leaf 55990941) (leaf 106115288703145)) (.fork (leaf 871577492225609515379708264480) (leaf 57826173)))) (.fork (.fork (leaf 134702322573365) (.fork (leaf 134702322065461) (leaf 466194883345))) (.fork (.fork (leaf 4456897) (leaf 1193447346517305449837751713954)) (.fork (leaf 4424081) (leaf 451160662759))))) (.fork (.fork (.fork (leaf 139105066262651) (.fork (leaf 4522489) (leaf 4456873))) (.fork (.fork (leaf 58384765) (leaf 470624609051)) (.fork (leaf 97318524526737) (leaf 89619526868995)))) (.fork (.fork (.fork (leaf 1129071441200555326253214793800) (leaf 62129856700463)) (.fork (leaf 817101480593356630685620125706) (leaf 139104127590573))) (.fork (.fork (leaf 463107498759) (leaf 4260217)) (.fork (leaf 58384657) (leaf 72020360470531)))))) (.fork (.fork (.fork (.fork (leaf 138004481400955) (.fork (leaf 4440549) (leaf 55417431))) (.fork (.fork (leaf 24740957921293) (leaf 4555189)) (.fork (leaf 41743278143) (leaf 53188935)))) (.fork (.fork (.fork (leaf 4334095) (leaf 57252663)) (.fork (leaf 1064700371882249584611865968686) (leaf 141304224751857))) (.fork (.fork (leaf 120406925860891) (leaf 16512123694669062235)) (.fork (leaf 4456937) (leaf 1010224359954776731096469012504))))) (.fork (.fork (.fork (leaf 56335047) (.fork (leaf 124801751228515) (leaf 5014111))) (.fork (.fork (leaf 54319569) (leaf 4456911)) (.fork (leaf 62127843418185) (leaf 125906229502117)))) (.fork (.fork (.fork (leaf 476665144109) (leaf 141304358985967)) (.fork (leaf 1124119076801887445271303995462) (leaf 54628696190))) (.fork (.fork (leaf 55810695) (leaf 43354087511)) (.fork (leaf 1183547452611514839356069363806) (leaf 440556167885))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29140078338053) (.fork (leaf 4538829) (leaf 66528440148023))) (.fork (.fork (leaf 139104933028021) (leaf 472235418401)) (.fork (leaf 4440499) (leaf 38521659407)))) (.fork (.fork (leaf 4505987) (.fork (leaf 1134023806189564056888371396682) (leaf 4407707))) (.fork (.fork (leaf 141300197744801) (leaf 133606166782051)) (.fork (leaf 54893079) (leaf 137997233119339))))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (.fork (leaf 58384719) (leaf 140204578791547))) (.fork (.fork (leaf 124808731320451) (leaf 65428391780451)) (.fork (leaf 50467438656) (leaf 116008879808643)))) (.fork (.fork (.fork (leaf 452637237995) (leaf 134702322327605)) (.fork (leaf 69825498701903) (leaf 4972590))) (.fork (.fork (leaf 53328528793617) (leaf 911196409186092210184164016176)) (.fork (leaf 467671458581) (leaf 131404458745903)))))) (.fork (.fork (.fork (.fork (leaf 141304358969585) (.fork (leaf 26941189365801) (leaf 62129722662957))) (.fork (.fork (leaf 16404006515675783203) (leaf 48933703852041)) (.fork (leaf 460154348287) (leaf 138001528610971)))) (.fork (.fork (.fork (leaf 679) (leaf 54155709)) (.fork (leaf 62127843434569) (leaf 4571565))) (.fork (.fork (leaf 4465183) (leaf 945862961526514563876414799934)) (.fork (leaf 66527500738633) (leaf 53689057392))))) (.fork (.fork (.fork (leaf 455858856691) (.fork (leaf 43433863553039) (leaf 1084492905179650891422031331382))) (.fork (.fork (leaf 42951385169) (leaf 1138976170883411369896697168012)) (.fork (leaf 4555249) (leaf 68725987057749)))) (.fork (.fork (.fork (leaf 4407683) (leaf 16476112489837125755)) (.fork (leaf 102814740275227) (leaf 56695539))) (.fork (.fork (leaf 127008962797667) (leaf 54712833)) (.fork (leaf 137997233135739) (leaf 95118829920301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4555259) (.fork (leaf 1158785629216065251710269030484) (leaf 4391293))) (.fork (.fork (leaf 100615985504407) (leaf 42280214599)) (.fork (leaf 4440541) (leaf 92919001391241)))) (.fork (.fork (leaf 53385567) (.fork (leaf 53332555735117) (leaf 138004750229731))) (.fork (.fork (leaf 4522393) (leaf 124801482776643)) (.fork (leaf 931005867666333557035696324664) (leaf 53331750363153))))) (.fork (.fork (.fork (leaf 478275953455) (.fork (leaf 119311441666247) (leaf 132506789388489))) (.fork (.fork (leaf 55974555) (leaf 101717107974297)) (.fork (leaf 43891023967) (leaf 1238016210762704572061983604852)))) (.fork (.fork (.fork (leaf 57809787) (leaf 39058595863)) (.fork (leaf 140203773255855) (leaf 466060649233))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 881482221023039860632889884708)) (.fork (leaf 133605898084451) (leaf 990405230067978467210733617168)))))) (.fork (.fork (.fork (.fork (leaf 451026428647) (.fork (leaf 1049828770395719859609753681960) (leaf 58384753))) (.fork (.fork (leaf 4407723) (leaf 139105067032699)) (.fork (leaf 119311441764563) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 50064736314)) (.fork (leaf 85222151577731) (leaf 55237185))) (.fork (.fork (leaf 4276489) (leaf 40266702889)) (.fork (leaf 911196409186092210183895384112) (leaf 57072417))))) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 136904835670185) (leaf 88520954912905))) (.fork (.fork (leaf 56154801) (leaf 45099130993)) (.fork (leaf 57990033) (leaf 4522453)))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 66528037642341)) (.fork (leaf 53286355050) (leaf 127008828350631))) (.fork (.fork (leaf 55630449) (leaf 1084509830141125496230477217846)) (.fork (leaf 1138976170440675999679115264076) (leaf 4489713)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97318390276241) (.fork (leaf 1267728283084220674327277469824) (leaf 119311307448473))) (.fork (.fork (leaf 107212249784323) (leaf 4211019)) (.fork (leaf 87421577420827) (leaf 46574649350)))) (.fork (.fork (leaf 447939044063) (.fork (leaf 4227369) (leaf 4325753))) (.fork (.fork (leaf 4440571) (leaf 114912724066501)) (.fork (leaf 4555237) (leaf 454113813233))))) (.fork (.fork (.fork (leaf 42334217674757) (.fork (leaf 767577834835439091427274276902) (leaf 130306155323469))) (.fork (.fork (leaf 461630923525) (leaf 673482905652448238364382052364)) (.fork (leaf 985462537371051437238592258062) (leaf 445120127705)))) (.fork (.fork (.fork (leaf 53331750395921) (leaf 58219437)) (.fork (leaf 105015105904783) (leaf 53332287348821))) (.fork (.fork (leaf 4538775) (leaf 457335431929)) (.fork (leaf 4571575) (leaf 649)))))) (.fork (.fork (.fork (.fork (leaf 85221748859011) (.fork (leaf 30239724216359) (leaf 827006209981051255601953849414))) (.fork (.fork (leaf 139104664461493) (leaf 577)) (.fork (leaf 4563499) (leaf 112706183602251)))) (.fork (.fork (.fork (leaf 4522395) (leaf 56875785)) (.fork (leaf 46734412161093) (leaf 133606435217507))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 55040553)) (.fork (leaf 137996964618331) (leaf 1049843277800703140339202981928))))) (.fork (.fork (.fork (leaf 58384737) (.fork (leaf 97318390292525) (leaf 138005018534011))) (.fork (.fork (leaf 97318389293101) (leaf 125908377215173)) (.fork (leaf 65427854876743) (leaf 4440501)))) (.fork (.fork (.fork (leaf 4260209) (leaf 1064700371882249584611597336622)) (.fork (leaf 62125695688749) (leaf 1208304440598833875863278780520))) (.fork (.fork (leaf 1010224360840251973481320742936) (leaf 26940249612297)) (.fork (leaf 106115557138605) (leaf 69823216607263))))))) (.fork (.fork (.fork (.fork (.fork (leaf 443777786579) (.fork (leaf 53331750412305) (leaf 124806046703747))) (.fork (.fork (leaf 58039191) (leaf 66528037642313)) (.fork (leaf 643) (leaf 53762445)))) (.fork (.fork (.fork (leaf 4440525) (leaf 69827109511223)) (.fork (leaf 138005287166179) (leaf 57629541))) (.fork (.fork (leaf 4465183) (leaf 18144022454287)) (.fork (leaf 4506057) (leaf 120406926254107))))) (.fork (.fork (.fork (leaf 464584073995) (.fork (leaf 47380054034) (leaf 125909316690019))) (.fork (.fork (leaf 737863646672391243276268879882) (leaf 137997098901595)) (.fork (leaf 141304224768237) (leaf 1158785629363652716749034913876)))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 633)) (.fork (leaf 110512261243017) (leaf 437468783299))) (.fork (.fork (leaf 112713163448397) (leaf 66528305913909)) (.fork (leaf 57432909) (leaf 4276569)))))) (.fork (.fork (.fork (.fork (leaf 99517815234611) (.fork (leaf 119311441666201) (leaf 51129505521691))) (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 62129856897071)) (.fork (leaf 16408563441617887363) (leaf 132507057823917)))) (.fork (.fork (.fork (leaf 56515293) (leaf 4407695)) (.fork (leaf 54499815) (leaf 931005867666333557036501762104))) (.fork (.fork (leaf 7129) (leaf 105015105872015)) (.fork (leaf 48933166964745) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 106115288703129) (.fork (leaf 871577492225609516479219892256) (leaf 33538661785629))) (.fork (.fork (leaf 53975463) (leaf 473711993635)) (.fork (leaf 103916265447477) (leaf 138003542139035)))) (.fork (.fork (.fork (leaf 56924943) (leaf 4489665)) (.fork (leaf 49259331630) (leaf 4456849))) (.fork (.fork (leaf 140204577906811) (leaf 841863304062557166928214392852)) (.fork (leaf 4473257) (leaf 58384767)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0, 60, 12, 48, 21] ⊆ d) (fit : Fit [0, 60, 12, 48, 21] [(22, 25), (25, 37)] d) : Claims (plus t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h ori sub fit,bLLLLLR h ori sub fit⟩,⟨bLLLLRL h ori sub fit,bLLLLRR h ori sub fit⟩⟩,⟨⟨bLLLRLL h ori sub fit,bLLLRLR h ori sub fit⟩,⟨bLLLRRL h ori sub fit,bLLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h ori sub fit,bLLRLLR h ori sub fit⟩,⟨bLLRLRL h ori sub fit,bLLRLRR h ori sub fit⟩⟩,⟨⟨bLLRRLL h ori sub fit,bLLRRLR h ori sub fit⟩,⟨bLLRRRL h ori sub fit,bLLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h ori sub fit,bLRLLLR h ori sub fit⟩,⟨bLRLLRL h ori sub fit,bLRLLRR h ori sub fit⟩⟩,⟨⟨bLRLRLL h ori sub fit,bLRLRLR h ori sub fit⟩,⟨bLRLRRL h ori sub fit,bLRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h ori sub fit,bLRRLLR h ori sub fit⟩,⟨bLRRLRL h ori sub fit,bLRRLRR h ori sub fit⟩⟩,⟨⟨bLRRRLL h ori sub fit,bLRRRLR h ori sub fit⟩,⟨bLRRRRL h ori sub fit,bLRRRRR h ori sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h ori sub fit,bRLLLLR h ori sub fit⟩,⟨bRLLLRL h ori sub fit,bRLLLRR h ori sub fit⟩⟩,⟨⟨bRLLRLL h ori sub fit,bRLLRLR h ori sub fit⟩,⟨bRLLRRL h ori sub fit,bRLLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h ori sub fit,bRLRLLR h ori sub fit⟩,⟨bRLRLRL h ori sub fit,bRLRLRR h ori sub fit⟩⟩,⟨⟨bRLRRLL h ori sub fit,bRLRRLR h ori sub fit⟩,⟨bRLRRRL h ori sub fit,bRLRRRR h ori sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h ori sub fit,bRRLLLR h ori sub fit⟩,⟨bRRLLRL h ori sub fit,bRRLLRR h ori sub fit⟩⟩,⟨⟨bRRLRLL h ori sub fit,bRRLRLR h ori sub fit⟩,⟨bRRLRRL h ori sub fit,bRRLRRR h ori sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h ori sub fit,bRRRLLR h ori sub fit⟩,⟨bRRRLRL h ori sub fit,bRRRLRR h ori sub fit⟩⟩,⟨⟨bRRRRLL h ori sub fit,bRRRRLR h ori sub fit⟩,⟨bRRRRRL h ori sub fit,bRRRRRR h ori sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [984185451792022408108281878,120139825651606370488344,8151543455024211173045014564,35846809353279433902883828381193537086132278,64095750325580225478420028559423,3961659608259595000986059673665,64313627772494452406802274422850,14383355602767939,127596536630518583370,116292382422731106390091,8451416384296620163979120718,8448998237509485726276882513,8451416384296690532723298387,559878120757257931113495510918467699,147384471681,109803245698,78929162243978103665840319288393709218534827495558,8212023098997335974059544719,3822993396831870252159535779984,36775956625,38386765970,38923702419,40534511764,43219194005,44830003350,45366939799,49125494936,51273240729,52884050074,53420986523,53957922972,54494859421,55568732318,56105668767,56642605216,57179541665,57716478114,58253414563,59327287460,59864223909,62548906150,64159715495,64696651944,66307461289,66844397738,170744811691,64987767121915256146639552876716,1901354979502,1907260625071,127989809984170758321,15624128417435836,15575371702440125,1038482444534174224814272,8451416384314775299976958172,303476245283290184458277089,64095780548725715844149396213986,35966588746435604242022936243009519496564963,2414432684983263628590909325426887180690417430663403,1761687081196,120541450478,122688147696,146312696049,125911208178,170726461683,305741993610885359085577106872766697716,150605435125,4565774347430860575136832295159,123761889529,148996395258,145238757629,146312433919,86238722273439383881367815941645631050595296612616,147384996105,64095819234351943512282986811659,297762730938119461884599637816354279694,133426352400,34482156471225555627140485267067154,37971087502987729356439623719227670,114098213143,35846809353279433902883828381193537086132506,118260847290719539484,1200341533860421441271563722594016331220651531157606691,121467608145554379049,117432083801528930611,1344012992422486294958008871585589908982561201649193279,244597424051107799771622916636940865857,252573684006177816238196290913606439234,2463393257448241757790378160817389586702225442443600,8153984033592630577723019603,4482700129461215894136961126892461298005,125910552919,89161234958923429303961611988374793111188594626908,8560440773122258826367439201,106551312390378294972770,265865153430275555696232120871325012323,150606221669,1840079802726,959924146214113622600290664,36206147532747944920301151966641484317430122,3644632100508856551023087980907,15324652449206642,1797660381557,1803565961590,15320253865824631,37808897559263344393583656522289531,340303219753805023871698071311899169149,1031704150026294503215488,145237709188,1798198038918,1798735696268,311057201673539447808240220712296157582,150605697423,148997968280,126769088193474859418,567164715057864448183450861143331229,1846523040158,1852427899296,121503641340619854241,1834710438306,306806014093868873628156406454549713856738529704,15478992077164971,1028742545615871454319022,1025495918658898573234607,1022249291701925692150192,15223485031092657,14682453367886259,1786386158004,14682447462109622,145239019959,281811021314183953288591506789509632440,121467801659600867769,15474204284391866,15421421283807675,148459786689,123125328636371276226,15131114779873734,69235813989854400959545846600136,126764729727234609609,38682501290526603175637321275183071092642255,4721985020816235739213540194724495856083,88066000847858773580431274631656733483131696583124,3268289863133344097525284803029,730416145139295392617681729139864373028979547398476246,70581075010332554258768285503962,1051739546661867618931166,567179788214572678761046820105851366,147386044903,3693336544184603113,148995609066,122688934379,1051739511868956834992621,123954087878666981870,15025548778312175,15175076990783984,576414167304315092601760240004043258,37078542594655460998596040481575420,8536047980341835442569941503]
def s1 := Replay.carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 121058583850887450247572432074293326704177874092757811846083938777987215091986122757918762687110269678057828544169898113442585980603812711419786889556416986855891380261883689954787115221546303797593049591525438400158944720556709070905466912415535758312945488566286687158582560858921692565550523444507784952203821469078238812606390511504064099847604020194420924528422404966464928706498290507287531509163738818602450537149309885018815858807806233488158546152632011429651546585184877038320193414023069632668232043034943738541493285472699787941283190687164036791313902638183871824202980907747485725798934741614013131412112525831718903249547365618587009957581564299042011927922624012311152559261362074249902708111005830750638701883701358429310852591760427412189815931854998863594900499296856895365882157637056410939907889201965246505469983748506201490071188814263132358450438043122872085820109270375942690640742797841750189564638995996698440526434385682721179614282582503382156804413755591517942510815963891788800221781100341589128386752078761843497849057191875438984689302889804116859972615620280411426895980935274931606246211485540701391509130353800647369130527450770540385097477154791961786293615240426049573022489016701042140766645268472319852953032062919196567306369077151214251314180791954410088279867871881632509042902357506753662023396156863556087464935915465344370883698688590994835283107886529142969306936841885721609515211230210778614338810726022733293654084083498764413744298589062890404234280461936690091838392012792363868642599836392747689819342032529123738155044434249616230345645203989697328749609984103715412398724365125231617250843349130203987232987875088661560499775548734580911347914254302628201994534475349084387899929385856882843713416393406793752682287498763852654023739457619524370564265286590546046648800702101348211733275425906783551989883922492082638405355388347988955734007879040532172413406612331276805654673832825891667273752070445671722317779273159054698986273924008336675674165709117127086404430193065818405814524433907743218856425200326433922782345818238408252527546195150638877659369156023321083535723473045688789746321610754511524761597452886471222336860203816381034072240161155194540297808823061170042578874471770708503391590498882330728514721300270682406367657344675822997051287570786029380390862253693562883182989829922258143517221285031016977922528576938305060838768424267449799209714454131473672901988425055568750591059484179128290577749330492306517923257409553911551120031830717877003470358070499394099903895206775096317097350835047409285241783679205314409138627573945139683175310895627893337279726738658755743551649099999432861054890171277422570122877149878217518331323222985250569690357274045142815442125241708034390467551798791850311339173248459447627332687754289433094605135741975541286731557684156592630353074179712544162156235480823856432477784204730559401603404526440310102825016125851990187217879162007271597871085633495289642453331898632019463020897556853725200124401386155334174175989374216233374663649137285335014757760352333714676147449753983882693190415369749289688521241979037936225020958499957425298529481911989304574799490772840685678535660791934647031740661031993266598885117299497335620340429968319120188253400412230883345924916427340328512839927612848607812616713938167593638188440834208516762898826088375805204081154534633857646420188318050935741401015994692587618858)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [148458738176,147386438145,311059716959742275538589418610991174149,122296565148254540295,135573836297,84776730019711454914702035512877163176652828840458,127161046494980149772,1051739115552189626389005,8398524109233535368553402895,8345329897430965788102201872,295711850489736188775409259190474259060337250833,126372767029025149458,8371927150906203168004215315,297674348734314108021956894882429628322611827220,305740289611161949215212099532488086038,38682441475266792854423040603865357403099680,128386126751916298803,8451413137669663191098036790,45110495644783211040979675639321143,90989004122520579011121121537226811674958311461433,1041729071504341245628990,121503834854666342976,126764681347112178241,123918058929422537283,124314230557874655812,8451413137669733559842214470,244591987919667144500475095206665294412,121936281575574475341,150607008334,127161042247548441167,3367337155829698736964179202640,68800059097207241285037682954834,90989004122520579011160741663113041916900956967507,88066000728069408861265608118170708138271052141148,303082807363423605350829432214898610782,69235813985132034476676201386594,20402606694,8533844405090736984523903591,1870148244072,41945271053836209382297112546185834,15122317612913259,70581075010332608579074835452529,20589403074207529472151292857833917951619998830137348722,15623750214062709,271179793743935201531046476141237637757,145237971583,120674974606304744065,69235813991036703948119510979206,38972980470317433800658056554738190186806825354918809981260431,4736615763168766612058005986942802563729,46935259005056291691348917409258768979621345560441043971487004086464418469,38052217102712429733446032191787686,14730843690865319,297762730898501753850008625134205670057,26774078166140795978310241201787563,69235815202176403069772645077677,69235818830280045900932190638768,14590089022247612,303082401606292808860307489078749958846,2439314832576714665409562650273912344023744,15623756119839425,121900248380509000386,4179563652427549416711757435587,82949852973047826185738552011429001487106198213317,76006292801014731719675900597689718104484476097224,46710264522,148457951955,14827588903342811,127596536656289436384,35861911382346058989584543978681632156652263,300614932836298089847821992890011996498729997033,1038482426519775446143737,297762730957926503398663511738679300858,196735561082546016637584678490133959421,1798197318398,1785849221887,122296560900822831872,14179337922351910,34400759437766595860423767918940990,37484250259842012524943799266415425,1845984662339,1038482372476579113145156,196739374185455023465907422772568724293,1845986104134,1857798705991,140938351435,117432079554097222476,14808364562631199524194012085828302203164726096,271180036934751020713509114522490377043,244597423456874819511891398246761239380,1031694024579704590013271,37808897559263787151593374316860250,11169720492843011442752615704951481882287906757872555518785742803817,36843219267795362675362925625846748806222713,294727840996886766499319826449681087925468631932,294727497991594592443221663943957535976337806206,30506011840789485154589468643824513,285803329829581245551024742556783186819,532374232387833465962916436630410116,3070233959825051595828614075269,8451637450077511537241461641,14836409692427146,1312285674574777629875369380464749965480849,6099033274804232426413989097672820246152851457188593737523787642438270339617684,8207659807779973084289296443001086775107261336,69927251863552292394157164565402,5027157135411371524408303438998029057507668445562199610280,311059554541992192645243296406311113645,4575714142308980677426222142382,2504638410930206115896554092240310257161136,4833217762395335503453115126705,294727710328457868858949856513831834126475432884,64551381168808963453445864526777,95142064855619948178544925005492386080550140771654288623186581980812231,25151445798269497118827035401327561,2463369707861312109452340699098893670032475127124938,111273696887646449669068,2480175237227036855928376740146708434010930350756819,64096495023885108089991647564757,128386078372599272407,2480175237227042172840359879810200049239171472135137,69236451098485560043946663580658,8183255918123063861530694645,8156659550091542019687158774,302666563282271494281637393868691103772659782649,304629028859742189118092537076684159585186059259,305610261648477536536320108680680687491449197564,307572727225948231372775251888673743303975474174,110094114126036355355647]
def s2 := Replay.carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 158564202597317090826287413538848066344179733838754029229495798573455284767709472729613428352180311473637596210555425270459187123919321677313782231602613354915380242200017903824018215657340234486742358038145774385069996793033231076102209168804782157945500717759247869514856040710581102300059622175530277653553968938373317979531188459083856396482744245416480731050250601928268955225492157686106108925436657093691876309669979340287099710254014437371203965704569543070183106880336218891006750497795540056201339144843002726034114930529049479279859834551905293777342863028531539181487589589641028911474527392355756251092196136844986623017247807901060996774087131709033519186202698687177788765365866337954508682845636397249819840472106201401152361452098736004816608431657608527086165335381629888762489679536163686290078328920128245466737350645645980812788758170417408454367328950807189245384389569160739955470496786860648459375867296509338598058753092123937759508658340564288768590106283283074454094303362182036730374722663587179614689505429167118705397459739239434463898606481619551645216858945659580955958757493921628282073971902183205130078830109979385809131348510967507194096228626487994997305387423321321416059809168977292427580465434003428333295151872098038165453184630118946012418954205697764061903819254606317920271411288016274780372166107936392064972679680372207389434128051991586619380445491359573253016931672249470674820668544939779925447593512132195625773009376024805482196262718837070374739762242844847648874507296173204059559429904657208695474059907961196028169809477699851647117128663420103819274667464595997943052738897915311478200565128276474157602932624375053700691147984929919324074128042328496254774942499652431276242309778954898087256170102285231827157440659600445120538079703741386894182631417679504261477133744259060112236974826081880035087499255638484420306293707526650221555331749475575412568685907649938154509007764811520795160953893264873177419725139560276503041865427510352177839092889058240494181005264761600209411160903128429306673010191723035500036964362914966306350566629047061557556140067191478985587367139998698507843071663206182249785853025071865425360610497712238709724294361979362741700413650003978422453261654570313957219279184140877494946877334533093816470543440741423847449552021913491114064665016344060443285907426377297904324973626609931094668125045760115820260261370855690480320252121234494906330512795642536007079477965566633728468808430786809891337540412301618661108838563021213268331457818171828399005581111603271246050161036805870795213736660575946100108650990159238961120428800293955073161000831681418853785099935768983416779492183508847411479219337760549242623860536941982957630492942078756697148127686526775158096250865025534507137304445100910891117235489582955454312327102189533139526778780275888633080159282716839760898211094314083758551603771926821742348117719548179314190847960066490859950161116708262912189844550740087837495782729202560722636877818778501666916881623972489905068215325134616516728197816877877943283484804130934646924032355579987339985051039940170670201405773684953228520294068397826801285847221531151434197478470470942249041748174486829647996791626797650031120203729651878740192731636638414187582402462986255432532149152581330046576741808491678204507926769869057901105627034958214759873211235690916610050)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [283144549279841255679351079270186554397,4575714142308998702820921644062,9833197860365142662722582444608522269206364668666198791207,5358039045545741793034449818665,124314375698778887212,2480178047126387022481593868389608011879870638429251,4338039321449963725856814863428,3961699507091521129016755229767,4337971620718603565688125330504,274454940333379726998606927,37971137029051781328765050830296144,266528063735506930964549791254217921617,148459983954,123918058931033347156,303467979844908465599124569,69235813991036703948121926898778,8451637449356935600889205851,38682441475266792854423040459743572257477724,36347989608005851935649620457165917,4199311454362698736779508880478,24015571421209230546577961925252192,297762730898501753850008625132058186849,29857420400348812579478538015904866,3723878398533908730527935632483,37970849813664483375029323816408165,37971156855437289494456716139041894,34400759437766595860423767918646375,244591987919674399236038446894653281384,36997363477330665144080504037938281,36997413008230420575052420924675178,24015403004543931401038843736167531,38782482959815263049639250856088686,3961659608259324778411347678319,2614616411533125878225601500272,4912437462133768681051288769649,4516285764802221305012859180146,3307908780684086572792722691188,2693854246634682870958395888758,3644650234838908665829292250232,3248480404358026903089244673145,3644650234838872628229737813114,3644650234838908665822849799291,3307908780684086572791647114364,3723878398533908756916214699134,3723869935610413541557664486527,4120135278462438794664872514688,3723878398533908756920509666434,4516285765982939033117445461123,4516285765982939033117443495044,4516266421989107470946063881349,4516285765982939033116906624134,4516285765982812925730270483591,4654951976229964090230274462856,4635142517454610866992379991177,4635142516864261006841076126858,4991675297235325671585865274507,4635142517454556817199781778572,3723878398533872701730916668557,4338039321449963725853593113742,4338039320564501984921908876431,4338039321449963725856814339216,3406956072347351475513652417681,4833217762395335503453114078354,3961620920271913868842934473875,3961659608259595000986596676756,4575714140242945341170752361621,4575714142308998702820923479190,11107018054345552226680508951688139331301643417,10527187777519456040206032219439163946605876378,10883939814321707678706251463424657362205643931,146526066145070976717710275041220724235848904053916,10750244229500660261384961928487635270785045661,10125714474249002219938788087332641783094023326,1762224018593,1774036620450,1810011362467,1810548298916,1834173502629,1881960846502,1894310384807,5486784809631421341623958738088,44785719597174923942692205560665257,44461201043516497215909049540089002,44947978874004137306083783570953387,44785977091124784314196519618745516,43812421430149504133847051557016749,44786076203709068153779755927016622,45435113311025921607346067968169135,44461557650050641426996599906440368,4736716620114328340358944851130610750641,38803245693227757678421519636638503999542450,2918428407213271075427887035313955492238515,4736724327786593931330864671223300691124,350936555694264008684753275828303762613,146312959158,5397653126802873961831221793976,44217812128272677170821682524656826,44217990394058842542234905365320892,44218069622222537542325996582737086,44218049870799285927118155486926016,44218168734806821381909232891008194,7883151592712914041070687432,139865724105,139865789642,2836760639152245844196677129530331121489100,42269789607494636109080268566762702,138791064783,138791326928,138791982289,138792113362,343625801717446971383782336996761867476,145236661461,145236923606,145237447895,145238496472,145238889689,145239282906,43893293574614250444038526504080604,43893650181148394655126076870431966,150606681311,5556109451831402637018309694689,45515886342906384077954306606961891,45516064608692549449367529447625957,144158790886,144159577319,43567685481380364176538565123380457,147387094250,5437267208060006130627993769196,148459918573,148460836078,5476881289317138299424765744368,44867027501375695995801217406473458,44867086978116139380684467528078580,148998493429,45029286778204909359192795416761591,45029366006368604359283886634177784,45029465118952888198867122942448890,140937303291,140939924732,140940973309,142014452990,547221897164575450549104420306556159,125539552712201344257,126332283006326478082,69235813992955435547764557419781,20449310455469747490145526088672369114209093000986989831,124314472455802131720,558093268712135992523297119877666058,127989809983096886539,8615846824533484254498002188,123125280256248845582,166441856444660025612658211763647387883485074058094554748177,36843219267795729181776880734129774940722453,20581011483265365810265073901266469769799111073356420375,554523564621892117937061686239761689,554523564621893003380777224298435867,20581013675517821806619451266214840729921893752413197597,37202557447264359055945085551459665806038304,124710789224084608291,125539504332078912805,4586521565243464228630873813984763254056,125539552713275217194,4601143073207005451210001295472451392813,4586521565253371375722615702271308928304,127125013299914675509,127989761602974455094,118296880485785015610,121467801658526995772,119053577583770801470,119089610778836276544,120710959421247788353,2446561234791766005239348658833204939231585435227460,120711007801370219847,2446561502400708387606826364515379128699698555229513,120674974607915554123,120711007802981029197,164235002993937070758853244912199986183318574902133559235920,543652193074331871110774166021543250,36472992052585609469737219363277668569781590,3049092192575986951805936803254530428999000,2967424424514961720574726897470906058249563,2989202495997901782236382872346539223782750,3010980567480841843898038847222172389315937,3021869603222311874728866834659988972082532,219333248505396126329505793352906413414,304413576891686011279253352534727824745,3961699507091521096030601090411,34401264526975211570229864595395949,34401264526975211570229864594412911,34400789154372610601545474997753201,32291636405231357677767748917237107,32291636424574613711617968346076533,34238985495088146722386423364818295,38620203875945421084130078857467258,26773998937976510772478590708946299,36835133924361464179372770690438525,40729594281769365617581106337092991,32940752769725387986456499514873217,20203310429922295510724108389651851,220661827365028850651958753277446886797,3049097510705073143356518418895975847990671,38803229741518084215638617454737763683702161,2967429076082324593615180072895991424292244,362234994638955640049776236956856423831,356911753345538916631358250414921553306,29856826167367814509814035403675036,88065688626536958410237262300772928968253761656222,4757443903971652270412137347750317216869273810187294971295,90989004122527890414204376580424069034048866063777,1312285672546467317063593985411088289895842,1132582020774673485057561870645615002916260,78929162227644550053635273042151728061809953346981,84776730019711454914702050021020106358311085151655,699389860109333570172621569175403847986777805692569076581723280809,128285350109823019194969492106852177330,249905248999732955276525489797707044276,34400878286055439148925267734697397,9833179898875216803956658095132899612981051190829436900796,2447661063330048512720323292452462393105861654451646,19721992341941682805469672339437155862404489917459699140,4331965722258202627208587964369940354505,1048517491344462476842443,69909253375505328485190044751309,8533844406189608695457748431,271177440578341782070598846770808886737,69691375927705657841269740213715,1051738321682768973370843,8424816769656296485252339165,568949567110239497726448377653204446,2528407556556816421721069184797808806231793400387039,8478009210553279853588747746,565379863012743101186143503030162915,567164715056655078543100153860986341,64551342483182735785312273929702,121467608145554380263,4601143073207005451210001302069521159656,4601143073197098295116248308012542858729,69909257002875334939249959605739,8615847119681389467405227500,68344497162750221343874805241327,547040583443329621169287440901182963,29856974733472189069246165476152821,317876058045839865010221306329915910777189340662,2496254565137026954581834401549487125096085896402423,2528404791258953328915313917759957864324391495636474,8507030218860193392587249147,4691414466018011548003170524464172602879]
def s3 := Replay.carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 197309675557711447618517247984935388656170960844554544143462628206612978906037246405052016608012004621826459987134883338972539034761688958153831297088619662550279333200174469646176517387890821951233550902833238194608308576509541197323693945720796446457234079896659756347521353287864759495748992784156010026117266649104037678542423451906030851813242205586027053766739813123174248556784689047332246580375119304552371552146111295923100179679948115861649420583106470819637843758932019659488663581650294912317253562659761276978594078640300012977881871598312928109831617224541068893761254242291007118621606959730634467165742391346837055211399047744943153018320341744362138263108592945201414118573156987480013261056807194387092250873196975178457137468341080416426716655342003423327088678829193589944773616824771049354418115738431489284014393193172978854534465243808119490575604819162116002318653689502264738609250116854114777875862127479881754929914968192962917794982035126319783987692270167121910531669779643227874145243135379653444584465704643644860563891612790028040793827191784738810007297401885776047425614203281562664151803866703088981134828090723405224779911133381721049441256911046562082835047137172102337370153723968282815446273179993234267238620294347011654272694190648009041109604613355038345814648956940501039557752065522213198703430740295873734211494559324830127247994510208196549739565614106970412599767726999163624628740317337376315154765797784635154704377645602549590768534393413351331753841288712665838945073080869143155979057446424894948825953755667542185559315776865725313297007094794750317739552726069328971056076626828916639876780921718358753589045922358133866561925047411718444051204356494655659999366699057972950149766652606109918585102935943558712124840215534503724445457282727610137599345844875026469705490569727810743851219885698253801432448913993684215337398424012775883096839006968879597831898589362342727343967461779589183187424106635091399491108978968746335506910820836235076618642915839719289381665688878970507943908895517611144820338997774275619114691854007006189374332173194118374251100805355610548723456049250618097377549082723009403776817361857795524563136173086549508533891233032440795780250252373812648619106596820697831319379247909232551603523791072451698379498407335304847657135141637047619505927308424138911051931501118626982029049006389649662902356215767557007690071662069590481283283379269384492935683309468127478069405045308437914258371611100197775008430668540115732362796046208427652605124201939619685450263115577479999312840161734755522891574987502705601141816046660771613665581300760510962065673503947273147057638783852140821228215485204687203935316971114115812565398359913961716250289343204371408149084095835477902276089746358667979852261884551386703079684301867227814466004736497719976117833310922278693458632229420111543103747856865922411221413072924223330077481936208550897023542275383914296599130178340043353670940184953350103631875727615248619325040289053224989136708557162084757439086948274174402559806420631961851775410918404253326795979134532662172846084186871339445415475083092067732006945747377948406979472314856391239149235214456156448657363247992984234921076916720584893286661586917616401928650455398385293642385447230795034884119562619066200406385039466235653052393731811140456859551389974692777209447209994977010727994613938093082528075309666675714142720667634763554212525304572477107901065008034913500633956708520186135382914594350870183937056142732919192509935386943634947002366653954418411930670755525654806003448764452575204847826823015218266803514821200928718250833399823835327206063595033615744832754295131907888997589208714485485561042756165812012262553244503088382318795049345067942876188347621534928794820539624128894588210447948660051853554949915896333792492479525279848442777074)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [565232676908339335781865885956937238,36711272116292281423747020987856075683370523,7965365632176601307259180573,2414407931161543758671389886831272523331041799280159,1051739150345117590459937,8534839054684247048303482405,536331471165347983835383557687186983,233962301564954213651421278132505646632,70580908382810644895949970019884,169727544830055051395308170897972666396919911024935240308275,40242687687381390667784776989447733,1048517509072986083399222,559878120758468183801602772959041084,366887455121130308600791643515655132734,359576782283967649014792691971842217536,36472992052585668895694808339989382037313089,559878120776602071095822210579633730,162052959838265000531705310262532193951332374688093405877828,8425041082045989695397926469,565394975812547989158280073147684424,44217574414771062262949809348253258,3010980567156293577258751758876491555903054,281815159004983351772886099363722729039,8424816769656296485252339280,8478009210553350222332925523,112692685562221422453917425194896618833640752834509375247128152,308643162995477701283568966365760864656262534745,29856974723800044138097053927773787,94225387176225045088460890468886163880890822180500649556428189446805086,22068053987224314990913578076608096,8369199393371902084001928803,169727598727312477600173257928571228719590225034542638536292,221990243905959997540595032722611050095,772094465794574496959011806410387358098483168715273276081733441980580664945,4601143073197098299838614790882188072562,529029348126754341461529853155186291,4333299087964585534618404165182371763829,124710547331526497911,1312266398578269158954223516817136214611576,37078542594657232066190901764167289,2504638410930206119524807686988434405168768,29856974723799453842295492120581761,1041729107541934894618242,8664523288791314746237851010320914691902713107416375017492444051776308963897384276386997315396694792069831783757223570,1048517509358860717889171,69909257002875335211928843458197,35992595757355259388912373816960181220775574,169747532535443707141347871707131304290206410843286199703197,294816913309251991351515999386922427572499355295,576495772315336434556851234006439584,8507248038050211569595913893,8507248038050141200851736238,38803245693227757678420338630653635521320624,29856826167367962137818616701556401,1051739150345126180394684,6447142319150858909399628435975628982694904637130390430278960163819709790262987,1406931369418625690387893446154504492252734043795330764,37484279947431151083997409745245920,7965365632176601307259180860,567244099596145945448374876422084413,4778969008013945914288986662990705382005978820635062480498686800972864231482575648198974687614875467532962959090209766686381414220,4453450136612995029384771862193160886095,124710595710038120305,567245862637950685594807562069448575,2504629105766209310339425597183171434551169,2504629105766209310339425597183171434551171,37403100767231881279788628933220228,6155208559730273670599878962157263625114503860514682443657,1904775371441559807986773444459188290165595657345641944775578907793703573785778068,68632568461410244540972658842672571985988716444566228414027635065668621792477529010165175245613406135,164303309818928353029119377244092026897011034491690871330749,4413548193463811204476172416830633768997372162893428967877832648774312819969106086310920257100331933318014202508961231883944957933,19721992341941900602135886924655322919983420502490322926,32453915548341664379815691530016751,8313569029733157042841982971,3420107136281630025896642626296596127986043370994611537449429638299711997895915384437053439]
def s4 := Replay.carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 62667691147018770949935173508182260732854587486857939935278317200478510465951538255402989580182943664086220986615289226304815144764143855563127279866805067166634696517131115600130329194701566543877112695846982268984728038849895127030472346618158810929747683198235145005568848529022322020155220768143257969904949419056590426236908342340458042711803015443942746838936426407810880357909478573411210201433165665534440137362263976335368690877333106508948963013150862381583063903971369726176184457681785584964628250909921056484851408842610469551207552915026578444323396316504840999808333940004187832629314877859296426164751716584174356889955653116214780628825484831772357950565830402171899333417708242469471841325233959903754777876760714626713333363663799429613812589935882795485746765041256747843479695177343086793813510412815908698651249388267485113716208268460332626210553642788239022110934015277885160892040553948285539390239362726073418234991017217867696385235300428843063305142819787931822400508668675937139835163634793054206220765392491701977920244495443210251257706979114310464652392844302634565796735403916151034068334537951672610576871101890965483566512314187050877263524863851475001924740489601527231269519658065588180716384090819042288017415471957039069908211333865323205745350577737871606567926975078846158821290203747573458937659410219220719939287504991226144736043420938156559220314131282804857962968555141830576055192043261498813498748025577201328556261946308520881385520869618756052368097950673435167637127942640808245387497158387750184436205851081209416612118148990979866364464933421162697189238259958007491401108755926637225579525518489844476831350459282492121668124448188881849337816303233231476590430486575859255058768934469269792221049575786190975577128842240553556090130954456395223052304752684063619022972729551455563603437681507144221201960808906612186910296887570837776506757936450359653275194921877200025216675411512826628537569077551245546724409535767251506451927308842319711794839398395440010693198665805651772611743488019747157969144349098223333438794229899784736969366279790378333535637424111318282984124096761120020606826072581041608309628370434808996780351867315418517506568282321646015922365803265489522781895863094312077396427607997069312842058143734542631423969253610340738963498763706550621884431035001385068611966449331922916619345732272923115599675219823508082718642485072276823472730347998931275796869407782821867838352627280525406245516569028473864081047484847838125724686207689802434598459374279079882736733007345259720023674603968409487407333377286709129593775320712263908160515463489730982053374156462254242271211754224408762117090000082301196951778450032035064257652745708561540408629342417487435775111675113098750747364618752293364081452859169576314257381151519530302909562734976079306707134963137251942871824113932550489624040930197013608760910616454378243227701457044978554077816083614718346966367780270650085915847975053332713424205900670900993678155428631610192570957693044)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [15505369269379078811221362790498220688646081446559350246668271614294323402472926709343152387156733946075159,4516266421989107470946059720728,1845983221786,10348678365438801206981567403352444600041347132,84777220636105822507281525392658216848435351492669,88065599303766800461034770020027872485936325564540,38067225435891838160488710591369944214870145,6261846796260343450225083898599233877014106127059640760618924308452147279796359,27585225986601521151303505958017271,2967433065957455996594894795497731973257509,233962301564917944548433045784204646707,4677450348870318467740678905837886708021,308768000409546273543840592496211931698878585145,69909260629505039838295317289276,2579200715587405730527114056691923492225539925580097,38633434255168223333204980005715704146250893363110484046709029867611046133213646638146243204276554829505155406148,169747533139772894714092267987145383979807642881851360647494,32453885830527166072562766548572487,4692071856823952525224060317288225380688,10750195229504924530900638385899874640948468053,10125714474249002219938788087476767967359899990,317876188718921790901635134230184412847604668761,20721706229928632769135362868149275509494318279295408481,38803245693227757678422257506401452381608290,27098388734990814663153065205897572,38803245693227757678422257308210083428473190,20721706229928632769135362788909023146701995238279780720,38803245693227757678420338756772017273739663,1048517509020203082029456,570911811031785120832488057880517013,2439272291520546181833897151003737662167491,570911811031784087796805531636144582,8524416411485473280304826786645450664809811720285371731456913479687867858207824471240777313688401027774028935860427238,20718694437262579516028829277038634400392074487308327399,10125714474249002219938789415768442064013990376,694494991317174426788466517167441802786512022897007081,32534807470836656922542327879440874,570977825789833797331625842996746731,134470283181817740531354526329401211419010888309229,8207659807779973084289296443145208560789887470,11390226340037786144773073542748127932862480989142339731235958528495,316485093418338085545615241025593842116894094122050883100349541348167990682827138864594769718033112445887211370551792,1309861528508219086112880831505665932816460311950301147628149233,307072357332461889808663657850341530100,2592645885283025596789679687326291925538082022192577333577359760612950662294448774207638096612876441419258072590209620473,233962301564946960096539601573296216570,29856974740725743986883362989513211,28758998755804866103023771428312871073147941558378330257671526301794843950883929921012199692799]
def s5 := Replay.carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 59156394420335179444552544024924023924645499821529873796056631329897083498198027409838429435556306589596201699235539716746528821289826686743524935358745917352739507547401052968300211079569161792838767236007056455869688461332726516757473100790478855582707434652166260972945541391498273622896416863053021603349367262028154241879240377075006253967300254149877258829408029893295518235182903963149230294163005620987112317982859473695420485528693031556202231172730783638308656632298715326966108098067730614343579909385730287140175251702161908298637222140452850898729176528095444984084518050266086146578123725523484844590608948984728473631547903993550112940896092603912045874165948787614120231514648998283591258949568689722636576529583601254341784671634655039477757276509308452930588124391288918967811530303734422721984934449595043351667062526345947242995244827844891932248689928666050190770212788297268382867726819426542374222423595635069419687915068043870265010069613304348382861762300230831246753251707475639323041854699642903087854993400029086333467817374213297194220312078222470590776765190965092682430378840979009455335756264824952651196097529248119139633879547027651920408293990256820508959033048344422070793619366037693549951793636804511824437262852189409675951833147286340846462551427539401060118231377213626568470760446028989914244117023921650965275745418585029361661816284175911084410795034358799882189913847674610078956412131401847969978989728949984241977857222737353626412039307713819551164834596367388476882906641921005726816379260261394048719793613460993230053923643556718366222372993460089618025702491231404818672049548994302328738117313747918490168979091140452706610679442624922878446996052423422523188445384212025876824192557482759908236080394542258607017798650103612592756409530781866592617541997514863910631236353698665557856978427164451091125517059632432171263182810755974062951880887939859278195058248170847841853423370302115289922098701884135994661549984125317209785090655249512644140322048622272616733014563933422240783800533168721932283591119532764034775139098979681221351417654865905334690178162256930507007658746514263451205038278494978956640994678269593983009168085742732059014021838183252049173947284160593531998430924195129978035613513461719293047348979375478911305696050926123133850735855238268920869580697894985064296411891515652636690131427632474240180226313657408328931178485669300160752476513976984148071550763708441300674426093559404248541050269588929933485628469854330733563046112643766830460186439213776232883886153389140145947038604904657802653626952130622988642284070705772993236751211765183292060885952184585632642989654210713100773262017566373936572632890515969096163048681255426735906638336467069532728369662458653161618105532212065773636874949068865672097651966589315189595371395809523029570014375713415587056436568760587850181295791142539512376470819099561998363333618121479531615202633051892224152935721073197654899573091756257618869178165273254039147436683956620465593031745517)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [20718696629515035512383206641987005360514857166365104643,2592645885283025596789679687326291925538082031239165629515482806728827436864874015441612138652635488818531622630918822586,154937015138809254694170919531910883788521989446333,297762730888598233683335595109912681165,196734100451948944288804873913742072527,578212200768125867850180787944463113,1125560878690776394820393402342386264671575137618140011,23238743155935197955665223674300670464323132269,173989520115618166283477450740342715208903213529230410233364742707020457932486483729682305451177472347725959392503338434136480683,2592645885283025596789679687326291925538082022192577333577359760612950662294448774207638096612876441419258072590209620960,173989520115618166884887863178337369113691257020921813505898123284760584839786168732021372259870958308125717945793487359499672566,95036689584034895239839268017868489857319302182290373920597718008920821833843521779286604390913590260461369289333132017197797821491395805120586830186404022164473,436529439661302581242125481696466218596058603369948485048665741069238863240429254791541529072254516555289898207717837155856775700623939905162386643826359540565233667430252911615]
def s6 := Replay.carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 349421686492759456147226258703497599353978246072586745609857947689045503389578999293046515464213575144224542660537126580479571077056389143944404649182820093913064186966268290794882634680807373442905562083312938552570755861688940991464203589191375504308942861809191424517538140426231431659018283104119372558802402348675452798320327800000333931983197216034805495356143849335091574671768481888446286442698686317678012211083682041934747375384192842368267924723627686576711429701157753282385699771969733732852923607680500348042375699815588459363670491747274907643116805841454545722801749111001641433818161477507297106099483375648616383572161044365906862623307208965480285585740579042392202235939023938571642522023860054117593928402224130047274279468532093578031589495309501344944377570787967821477457383189206080996789633365956952092400280811450229311046246094021042072380480270037160633342687149498292444949681897818212632586508970490338588327213418129962015395843741018339884382782984651450587130450151202916139546448782075105515875872155803325476286171539356886682031090623797125815983595462309127557790629552922891937978678827565965765804013398405352771627062608321286904700840521274770578632727125840299402487371871945570012468085713838722718694232107937765931191819424445509563242539482567465138445008852511248123001238615393581406307969214752390829376621280126428024689914008639416599088710736377950873498263330540766140073334272940287703350119441234680819520568774479981654964517259581175052863187602398077825890066156476605470810694985593918047132297974781624662033341757498281273259953122296053703238736781210898702319034989852489227353976178944479355109383583943089928544647092518810584178047701327852630391412240592270062259770670351126978428865881251872559152858561237989549918295314361083245644220861001887875307840291791999440401748857329818365421088335753521486171811653923191264407071139489214642921535850357207934685958003163514651784642339416980791946643445028123080476929342027208025862494024097143016783921473906518882172344092858737718856652394509296349388797003013048780228155727951960757779310980152109833779615911648253195514614568837671583899681866237866686273665848099628388753874339327757485567821683464111000935023996656166084708800614085338195489338091450715105317568994037788806798909293494368263800705583375613771510076730981413690051673507516610578763052292469922114194839151462216329605846044318951844435927012391894490627345831653113547789452172245907578442814814355606985441054422801635156650698647698766768921515758403651107113125544344274685700577081533334208610326568013616427744307885109217276526836486197564213103870485869108976914827418925409821610434589965982419950558528819107467510505444648982845720035980652397257048321270639241370032597)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [281815159004980933183323050761953778718,316485093418338085545615196206822744816660403099679850290204779171747475249668322280641397903850524611269123914177568,38803229741518044597930287319503132826180641,316485093418338085545615196206822744816660404203999710634214209772838896028156445165789408447926041755459355976768562,528804409455347000355622547974364211,7880733741073656191928867892,985574720703768204152118810611526589094965,4391781955624184819130839045767553981497,362234994718233369408034506071582579772,8151539913789796376506342462,300704261041001535493537171459701390906553900095,366887292782708737477606301156369898561,2967429076082324603288062675563905038326850,3021869602897763608088399082635996689439863,32453885830527166342785341260569727,9144400007775491243421273071796042681582361734,8609122225337674333951574607970674652257197192,1116259766574067504570180124971627593473219,34400957517845468795921689612590277,578199039156478248738738522048011463,2314082280026759870725047651201911092255944,578199039156478248756772711766793425,34400957528725801172453352184945874,1116259765843900762466087798420162444991702,8615833542823565050775149784,27098418445551609776146908988251357,302790409756199321472678572911572867195305303263,169747532534712554909268846696812914230919361662951125785832,2464382518668588766438062212812398433922353744420074,123125231877737225451,2967430405310508553880243159746167185710342,8369199392813455730207989010,8533844848983805534307458324,8451637450077722649916710171,306806253612776804315209615409048584060534529308,28204124288391254731475106550402873989162209281337029954421427366360721189935740726640130497829,196734181413226304626873256484921449766,1354812982023880568596364531583274383218073570003400152699313449,173086936721102476723399191274286866193139825902307137592624,173086936721102476723399191274286866193139825959482280025414,8523184196511125708978075642267423543435887425812152264847019597516644275042339462407080420828752463253321823643868668,69907524612027820875285382929918,4691416494722692889607125471141664235007]
def s7 := Replay.carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 885313121134891296599735461661980393316458716876282179501070061878049759068654564376008265034880684607875132042355859522901440320523467578038476341107173126960115582223685818560939345220525063874313663927406737592762226996433136185493276868442400522440284530192527431170726972979728799857033132582903117372877549762301271110654420336473133672413005444086952701276406005456391514673743555374510437999779978045557133591345635627240412016222172335124871788037220715886808393795439440299335742608705769825223544769808520007749594385306523908540945104833213340984612878717469101304899755813807193494558838987431920235851629533784275145506441060505280437289452072494666870186533105513858088085669044114687548432926293186517420423125998757022154917680686963003151258208221042717838484937556921606804082098856254555589979065896752728921680978345830847238665059643694751854868050465800573761356969547281670686043122828905131294586104575665122432177316465501819037930981618783909179480688757015255712663607647407314941037973511822591600803126281422304504994495978814475282909291655636693095787369959383928362386035915260101731803234998340071759942590228452387671626832683963472386719463315490260731946804623611303374303585587138838870906180107145621962222666065344171577854164456937543128616205869053144336179300323185623273286069525331320214570707167103529752915766076338892905419738841332878584016621366619312098490537244424113723673584768268371396289526996606001755738203263301469567445261546040881202197306921738197557016425778839158128931032019331654963700039842052910261732915453999259883921422907780357105897439920919819836565932096560058200900025301259991586194823552700584632703656712798030877538323788373159318528882824275427233368915521681740413586075303067405943506772831496358936748099530017895397022201798743447459562579824100287378842257344674883789403182848314677384035663639068293987621250764712223086979615136533285843755764086556750352586609173682456109888845661321287551457013921333577859867109592748147337099848345246653429482289386469564497682558723436427798162086940530022168084346621059858490928639849538848823429491601792120415310212841450519293176335707829979875783332869002277512592520826391082677454518433193726795999916571276975274024044923310984158236829785045445210024899852760805099721968804010711099016212185988455966939977879523941872823196318779184701484520853486881755101949341143968412113183811248241635775466506811158403282837229017200171744845132095992981475623839576151063468370102390816457002137298008827810167724078814576305573606275125133153908708220172285634708099292844801004277668207968443309105020354896304407312099690719008400840908646906749140037276761488894155250408875342995425042800185690298031861720384804864777701498419788622269399288549009780311475326709224968372803289042528321673123192255641151479587923642566121795997584462692168340035021999307379120768584466973618462980255882420043363879583595259152)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2183418504076092326793550591703039799827975,8533844848983805534307720722,85374812417503805733884641100555489375874628401213484415983134,29856974723800044570495403303640633,80553924677041616943078183348073366783196692958853518541102651,29856974723800339592255804840255037,285804384960600707011213509676953443903,528804429267223776993679060678843968,2941500292524812669680147242562,3644650234838314113696827481668,1116259766574156645925005290858644043210309,2967430406040942752696154964602677319802442,8507037007568299095548763723,90989004122527889765097938574527782651182913265228,2439314832576714661781899693642702051614285,5387806432348279205700546338382,8631829106262572350326595003270679236843475187073389305459,2967419105087613117273942953059006972075636,81962471942627599953677514275838189497840244185186400964714241,294727536103886005338456563266032829061151170318,3464766216988358961117589063568123642490273823863591334308955667930909,787115094971928975686143924322394926191062517993802670174180923439406128931,4736724327786591513478630894235364532026,1040427758363174525021737749300222600517076101783709993267458446962480455355201127476284874585715508387393369644920,8615837084598515163938791289,4516285765982884989921915051899,37212286064288032692953225855205247503409022,367550121552175152984178522314863157120,2510084923373220425679951425082609582055297,90303099989645240808399796356154041424916335211985001047655162224254852,1050648615683406247229459801942872123314858415070940040492140168630378356173997830646452672189572791339233950408582,1057562725047092412252366432819819931523452424494926134191502433250569179543935237904009802040817550400959966977929,37731153544924371732157023054657650547048809471205210724479677258320500133288406973337120308887948634672366460814,8451637450077652281172533136,559878120757253355600389289494290324,4453598765664889211439053914544022593440,308643162995477701283568966365760864656262537121,120895461284069652254504903797173536573682795306102225650090122007213857388241740832730864827515958995844177830,120491805527655399668461399319600369272102599868008608172312306371481758962050167506510541562168576875010564007,119647798036971053352188617230129201277889463951994680718776873678587371343649605097140774734624050622358462376,128656660600580054249795921706875798781338371229447688972818122639699204400925173423239807611240624319145025461,166441856442468040771062714762542952905802930144529474494396,4601143073355558255924246935057416069054,570896480361783624690214555511234497,29856974733472189069246165207654338,244591987919657471765626490882205589444,4736722380605930410362078749169836007366,1071090330323869692112354786871082623964301917171991548888297584456983420410526802115143290111736962299237303951308,8139956759090802884105264524930562237070908454457030828486620417059301803589095441413562838786087872521842946941755342,2504645057800341886315318076258040196669393,30506011848043777960063386676633566,319629880035037730313933567482963396520882166755992034085508500317531276637552000492308337985984003446714437214948465997822363120384974826,2532094851809704489665108569004466028086477217778972074087995793295861206320640867214703691772692813572255632668357664747,281815159173344406041517426980057292780,37902564644640584328047895808364371380960851264239989923565508767033529284799713021495875228005121234040990466067745263664531838705660,6448046946654346810412194631005645970833463785928003461787954108149434643030015]
def s8 := Replay.carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1810230321561217862469806849090023925748787817281664682387876019109413538147997880625061969795359648457736092190305581076619926185486710782241220277683373843885563930629126341350328905926413176368220908690573468621902749331408730025684647631675548656543161500770243726867380981315446667708352843385974050716460652835631555177943436317416158699201189251353590720740882833281528233598984662487015651971458481307576730712022617793384807921583017152158429244562642207260451067048995827244479708610850777990988487324138496264047184408996897120318822281891187559243109889998507522181513404123097583295961460017882089510819240334328091625910423304542058944903532328483988492640709493234576847166639170193860667510302506333343493891242973018824038906163226892709626673819822220516904386901390590048941252869626572672361661496629568194937464600567849442166152277218990064570965854847492107161991421213940199358120099545409105967112962111291214846153511877388306215151174771837227482742731621739155787785461453386729559000783303735387889040193159119880119604468457754073110976152517908110295921419449744011531664113622154947011349188056087548991054550019885474268967668574253308108371189386599001215978499183781176068265406408547295502952498042291657393494804956866909877333692434684498290728294819499499343307020393905028618382632946923662488372641745124664684821875046304419887890292844277057707239509248424436610073972007151611710391530946822487202690609595037786941122965894404639564477245140097015575865388578345199469702494989725729483127201549480421768429615077464925508525320696285031096923291224477017333557266070357828350547830531844599636934106247364381697155838849094497779177036687654450326818557034178352244848566154868982933712330084817956449869691371854057981935569355352603337348104111603080774678417357252119543116476867772631022219627063554480638311644551153561347148313730467855824680607342621465457106038335941096251821897224276629178060260024180783587987091486880023342220000410977064468580766010574844658231633413758447083434698212353222950503344160826019986768928000648003342045349852627058444435162325083104744459373791397076660777487869594643601828714709141620426480325167415347999063215552954809579631897198969267785566595603196325860571611802181157287752866922958480689827052043212116597719152815629839250125313931258464856088587128999693300122977638344440684788742605613825441179419534577991843513221178803520435616561466103538917744623053816846049632711222549508142761445526959647993682841290062819684038321042016416575975496782841945139400352592873782654102035238993906579060478152087512323782612098204001217027871213232537465204601670305440118147193807175832101379493402895531571733814852681766270006353788811502702408145988652315974547526542272654364482367349068887119361950335136061106941138474349569340857622174178070518174097621136370830780715124883915245997579448949760370707249578526695283082074500219724367069893091917632780356009338220315660095811239203211752390224990745020234833199344258612)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [29856974723800339790471362243764281,3367343201196612512266693288064,34401264523347696187571032771797121,244591987919657471617944412317443072266,30506011848043777960063386676633928,567164734880621997902429308996133250,2592645885283025628148840575126497339859694049635600820368188105583618554979073529707028092669283758162501829875619438985,1392033866098258827863359413468047088612385592014652010349765957880947514422785439390053708978895411661805611190699218186095214829971,24015403004544226639020414756757908,11107018054345552216776988637405097132108652949,317876058045839215854260861830085731347832414616,38803245693227757678422257596473444929020320,2592645885283025628148840575126497340588202296724095228064948174843566990507198723095856266483883559695552996492158542248,993532060070346623594532579642711557972247376676843193478060007413103749565141972878198094389078360650310683304365,21382311137173579066613215354710061189842659281935305559698539143992944191768488098367038786493760238187138582586551585251435693115462826149913087]
def s9 := Replay.carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 65924704023096571570684720410515503261080640649000085720281304135279328147103021157138809286507555973739614993711463944826387403212938317854461091339175999520581692716547602523376279419837030624469481577422450385002118640578302834747862686062657274954601909929516091484774849935658306150932381733226196785061658801522923943745884170324848201161591886182868940997706374791578897228062079932144964101505006884041245817104933220287561892539773014262777474749211578011133417336834175002580720917930105639413012908474354335837388730437261541593508354827238860046453219170283609449404229395860642862894919874345617249951461065839096348564890521265180954085025175577479560363702016822355713535204129558962052083980284551941623176413600103549452124083101616953186659307276496374460361829080847696708003298612510801401196006980139920762056237535051524100801839682703364557015594744461187969376180582254933368524675407544526728407916309483488689069124333722427923237588096265093525720893935827893498436738337446421742980483836372448147793615467347734592671551548634651907140136248617437017669500592991318535105855051200293010948379070173889301321621047209596803851331111878584926627278129445512511059239978937365818448525068649838250722144800783260588172682370707014710712263113256370846625853675734853845466935075583040407167730102211944961467285280084581546502939750709105035510412410789809991820698078992952371127728647755767415643027394840198546077377292274023237225357994303925598564321086286777265229608122376907169642247176647483342964422553747933068271578887981833994605561968649195378019372287873926647613282513858028849649149377738600802341878581395941387041462182329284414909288624342452287453739615165935131454532396865558019000303645367466430440766820428040474611814343976870705594618124637783678249839407634955223272560559519373267586833247633593292740819778690306511624942358267272056693346999592810082066613261518408001434808281836462124438104469925876294257521501318475568797442791708367486261264357833585927370598271776294705580766087189758422571370377199800169327352617363950245804645731163156639745362095271699486051129625339335914674025065847551208082435415138710914189489826383115737574434347956874651532036457774161086504311156919013914062062450405966173940203349829048217483743557453678273699088689270221203903749652513306063760582796312363739937040673527834448999221424914314979574313766452740416749040921781714336104404572826625240828757316456091422162572720985811324597053265259383470381881831378346705225614130667553070347077418243516787529791899717005696720744700098490824919186762250567408099215131580051362657744939222811150589669660156628309778617200594269836929964968657143240736405343521928154191393447884041133521325926068478057368859039756941589669366169)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [27098388734990814663153069501424208,367550365178822037176870511019734180433,24309140885626566414948164072607541318466511442,27720473603564763970092149312283510603960539499882973472715609321257411386,572760915008339202055508137424528192,572763808951891156921604470799704899,173989520266925566871724450319305448668396432948969257883263711042968683485396590128007865509773738242935291363364573922589778760,4824324571458805870954524047389830484034344643101270372925788805762971521365370348060764957787110322550330994665658759453629064011,2504616476883245345414067489313903758189388,69610107143990903405333585482355523013171768521006503828461150437150301589421425794579834185061354676469943878190454907725,572048045016980520498869773617947842687039229118938131844189024926038334549569584446663756027730642119209582794310336274080590,8690642723121028803978384271630416308675672889700151211305960291224159756914844562478586622768954315005293807167185743,294861819739838949280120990842162060450134336336,575849358923450520590523566881558651448415774455900826594780083373180843534892938764020590517010875020004929379376593029407569,3022383956111803815106754773034801228175776479394064924530453947074480960233538437417211086223008844860774464122436658859231213101906,980154761518866869061129152349218416868470488694740424448220149174987746047177564955777227837622427504998896214867,3072292010605978482579166228349376734837632346750829622883522579525544143774039698631930625532883357266527505919741923152152747942740,24759369370500726861772880938263257666425131594087967166119193659236788121789830979687776834079082581606779030301522964664269605454324565,25440780674527858321662872008158261917381670369732327847633090720968637454396141532806080944123235924319993894307397506476958294481150806,24895651631306153153750879152242258516616439349216839302421973071583157988311093090311437656087913250149422003102697873026807343259689815,25077361312380054876388210104214259650204849689388668817492345621378317810339442571142985418766354141539612633504264417510190993666843480,3039019974276528704264225258139659730396395101846319823981476824558168688080372191155450932659633682329358811388205080290205058048857,294861819739838462502290503202071885714492859226,3000202598558837296230127459561656558548284982791058391929090110429563989771093432432891290974175728235995334434745430284599419839323,3061201331829495223140852571612804400023886598449326356582840661203085658542817196139770727908466798954137941075896308864836851311452,3111109386323669890613264026927379906685742465806091054935909293654148842083318457354490267218341311359890982873201573157758386152285,1071090330323869691645009841056901546568456916988470569842006455602580283171432211184683692537203071998806305383262,8663553843824311621664101287375794439859847177898961176895053292489082094058305996698718688979706762852825329563706207,4671455213351515185629630910174900469662404776737699449437105784500674678286287333204230006990447835591394120919870546680356119392,69610107143990903405333585015075757875295594011884597850982689173399386024688669802923282905741142170669451113347034489700,571981269641647883268757190902301119111691497578458280570349505678673017045660782254658227426749151841079652748249128855774053,119647798036971053352188617230129201277889463951994680718776873678587371343649605097140774734624050622358463334,86955857111694481587020154863595216984404544533289016540569812658681600417839394613042026435984758783663636997441011829771202255975411482712149640455015,4763388597519709256171990990233839554141787713408466324914657821948940792011507208902991565692210218295660358939201050181132985192,1425322148787144018194999066981142199945302105569109383130811940313918087959313241565291218737616211629780554117889686394403368838016,82949496144787106614565366865370242286689558373249,169727544830055051395308168301517195358175572786992499499968,1425322149861390251616055687660889733718569276479094241993358980384352564259530594216178136840899461189750192377294659650341239366652,1649378821399689325244845746327004216854227428459539848086653878131350585074852280962809372999372500337822227457234134546048583052571950375347199]
def s10 := Replay.carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 170081683223940581643854715452945571933230071265264355503127357979571054075283764934948687912510460200954053390093441299832983450685501820773189804109783791524516594523603409829473128486650957026642737874914009592860067815101891789220423362847153717737844772131311779453295716690440184059018281681845405457900074240083157932414134361234302413995251034555119134170805167261413895711172248841021565533214445416801410898689688738643910949350470896657295948443961814738400435184298852059115396786057366621851276475380809007823770458679173693249775730092295813872254755780973107741400774873350476954988413660052590764035450882630253405650761635305661782304389183126065116388416881241798994016989349223893815592961665720855208831147961314783320258328692509891153626174840447460188895366337395555168287834171741735195178295127603590255522137184167309952202466466596565453589476175737997291440422983106305464108495980440133507410623533592828398589179458406842762455102803417224266065638063436595107763009734071624213241548473953366458827928289949445997029070367567300220975394132446409233444679785496564819121268617390804047098946578340431173733679473169606711967240839977309172646607021817248656900846375112241385932297480912206166320499885890191364218045395354619809522514437314618340744766913771959212592070050096955600766050293684405425836778904738927909377967571841296889667589757547875788130994021530302906508809742177038473109440686583128576560625301402985129094009459154175398965716570744900131253696507315319769536582571170606438310626676225847608774758541513577138236062335562657876814454632155160539015854061956125834652505558181124540682997437927674949131556123478549167995875948888675033819339116956765945477112024380489726871777583476128019997897031192248425403915894119676898780545230737272274408602324770564536619846373870987899667454821612541987077347882780112775276838982007938843654891971147698038437614082543823268888425207295794578200968713952669246257965083403463594420919104177120014096541527353909189610329355946832722416653921310222998056517100939352344163742950618218030784910169694034573502811999735003373214654632459825270157572160303984409317005269419233098618137637034400844402257336601298520002342131877737886601063342574564334488973410566686529436768452050632989728221539481402826047919368380588672138198907596814717528071473409093489211541831840471841042146292423143813015062451415484884494696862729456739791845451827405623961744189945549002171016934218031461368924045001626548938823419093329746617914045428776083209070475861905822523940030017675025428371602207581728237719871665435634092378543342913331324386435296068230600822091568923951036053755169186216505348797693559974379199674413325888745150997283751441884179991409971823038046393796273679967963302319524212052165154971421219159928784418037800142357080568056080171620190743769481190932326508876584479757065608596337685445782327081420469813627133670822409324)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [38803229741923663077021279180273104057443339,570911811031785120832593610996786190,29856974723800044570451415052887120,34401264547526950503678560564978784,316485093418338085545615196206822744816660403099679850290204779171747475249684661152220271389150145069699346976581085,4199373111055454801342875608543,8523185098791835952829443009601334221571252769800124522982126367033754301973705201879953423412765108204045627241375200,8577362857311878361746326689739031690553237411297014512150555270464592169409513866470648039513231867210154740728047073,3022576202260457586258858927435663847812592161603803501047539473329828448260266026262279341744000542319739323786060245800952350746084,29856974738309073029397391865193957,20179914781663816817038876953885777821033852792836564457,39516262470212843082599488244579763626513022640530986243490846161564232585182706106657387696230755065369279608401232827870818032788976,4671455213361630419407861555385177729488113520094222263752945599400346056557169154888216811923843816610718232266114379575833241079,35536663516926800193920150494356985,1038482426398829167846906,35977477782177074272853764230447336079336956,4199325962653197797241613723133,36347989610424589054654002088650238,4199335635830786269336103495167]
def s11 := Replay.carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 101347699880434538196580127734694691219421869231543912363843955049779591210831838279278545901776769496202847660305937789790389548293625394180114536899316246241620460739419933967211735355877490081267926214777094845886937663224539007988398053232327772689149619282597443655215282076165697329696553904623656691085874617524215146461569372487611285722628000666276915421339511342569512865324265852541783043741590031321142622484980216240391217737667765985663609770525556896441580465659231661256061925706932486372958107823333143441997044845736536748200111667743748884352452822761559648381131189089021307551000619633960165483607869519607304963614934242209123264960712659464023945104993813513295612907544996621295233650447759384514807329333730476666084415426235124618688031028196238711192211494132358194077160581135361551938999690922049832538765722834349360041017659943206997569997891413537165060977719475511348699629947111473339685528116848904174351247104566070174868402024348143236718778511485958804611313104958425520031690142729081632822574197305329369119359287203906930932736715185793494925450329720618186904506105236530606789869197009517467770008553051741141230263226850627539238452380772768619239167443480202691556920839563841635107484032906085087239343579719391287163473277101286013074227432504429378093953729636477261162525535868217962470121509084580277685706076363444114473046581540906845812161774320623139426320387355396359219301137312300330803105159672935578496953434241773001256909773227554631840160046196353438789043889261793655813891701569233804476956473073520555838524951826293972789833268230729063857625596302617539657246574055601105425240179419832894204183605008053719317267462636321504871556797008987463757829454419178589864825094622030772129868703045962560608697624895975544968811505993766013906571940686372653873016521098005802299524608066811679186512882952899696021418562695433759004873206829730067496836372743840712072696721653595337141988417034106277098167083204563123452165412266413665591319827692793259693505376472918633939484856618276069608283801248255075469997011013753899517808642268588008900131433579895322212779716676081562956879110014601519542865450799764631009941257935322526544439237376503303432137239268738509967102408818333474808820238842585538604173815776213993072754680911477809296119058021759481063855782558617741744941026081448437674481304605896416045899726251319135422392302157543902185190168092437133173116475699657246949685764876154192422980819199237097734016435212570739254207370911687694473517901122169970978864054633674788525376513170846275928648955557464630598237136797225345782225410709282718056763838877614210648758716740385696246312452048729473167474463615539265685366883774755180303253716100862643338793176567511807757210162819697058175890120283071677038114470361764192228681130059941536389145527589301301221920791859046915246451989676336)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [69691383182590831029883487757824,38803245693227757678421519726710496546956801,24015393121575798863379501210183170,136262178536884356192017247419265721859,30506011848043778122192973261972996,29856974733472189069246165207655941,30506011840787566585062228598957574,3307912407904249240252308235783,29856974740725743986883362721015304,32453885830527166577005508574848521,1050918240397635589228058185174552110179850,160191122384615196248673521439095399948,18913209855811595448959243808854784911940757005,68258460723429787190435565023761816995088552845694743874769837854872991055190389238385678217676316807747644558740709025296,126764632968600561169,69017936546041208619382311560722,26773998929514030035090420015408664,2967429076082324593615475382930757362558490,2923821084786264716932543426334345320834588,4199373110760162767775937898014,4331965722258202630602662773142931482143,24665952808803056385212735564969915102562199072,2414777276490107186611075852251546888162509640181281,2627259828111571688148068092710260341254023846086609305959278556136372514608763903903395265252095086577026312370312382364946268763616046065187,233962301564949377948124805230182114853,368943354017554176648773764804313430554076334801758189360910581663195206553155395348845015021519559266668008880970898802154251815,8533844848983805534306936361,313496052594898312578330247807572825768591472653320507328661833668043784630017031344061523622493344811209342907278777707405333475608340012,71879657775652450858650956189964017512516461358895998770880617911332158228297534507751372908601932345695217982226298938927,583287600305674964721934190460553186609778430695038177597569226615247597335954989573193035011008595832107186125774759345104437,71879662700903372198596710837453284908516572745266403310794447083001675971608859701168216058505855805753178963174144190010,71879662700903225407960857724844030030468186993863407579056511677051050422303523553124254465781046569275881846854419326527,173989520246751739699170450083494089530715001424888188106194854518196470725848280495687755017893828439802440553266506053007287875,712342381384030441700655975933973252910663628768543199990493843324619951579990078429024695978755208669972021137284109454149040948168870676495687737348826702,70296009878328202697223307650384844787347140393381266619882211671590724918275679272316153407331685633079647200644629112401,1425322149861400342225984953132952294320715187958954667303740400005229238560917660833051949544126091760374881645824835335910072624725,4823762508591078758699046946709194149690643722293681501298192506313432948739382160472097144885423141258756683031277108101227062871,588838196847034142652146343061026388801828364141747150473160244417906390574206195890544038733397407109925853059863067385505369,4762839590477086539975267318148224249449775882052722642718857461493160244150366535216154155389967933657515241128490197719263061594,2464382518668588766438062212812398433922353744422491,313496052594898973765441231112245969525243266509320543862713286395161622822470609065029089897066582646417601460882826512478846665747441246,4333296491816156267204589899934207157862,8139014636096279536657921096323321696881897314821591518750306137212977046536326207160753796793623450553904253842335337,581550966654266414774838549771009906271607843095302286422234277775208368309332963186184328926401632666806223620535065572910699,2592645885433387408611872940411756108930955800615538445285185970694245103364594332855075077439077297640464421136065734252,1060869473037234961423142611283009803305135850793475489661372072936152240563774933580377302094063363090701726361197,20048215946120654493273706506240048125566617399523911279,69691375927707477293315879183988,21238955111941954098423771583736846686068057553115719979619745690063844604031377389541254512108323816739687303982201102771832,71887843543342032521951158961817123960574556511773117758258288217755170634031476601293559913882519664117650717362773665401,588838196845801326891256040332777349701382278769075165661786571256462497654177098042959851129513666698931324178848240900351614,71887704405007651503946440601456770328438307323943818927149742025344086891326471001768588357254807101759294118957682894469,35498353562520027586880086553607694312384134,588838196845799222542015346481922294009595387927838686207956059168505730945683490502648685496899298680490341929616249645541010,319628754331143074211932339129870581396902622132879523982709760842759557556855948500572968435040319491531000239788507949013200628011345555,4823762508560794619391620383788496229718488068959981558077699597082020519689774124429260186466552172724382590965494877925310310039,3049084216640055236460821452539610069575321,173989520115618166283440754763034187392321158530539589030618822828403608583806069050446386793130275685002056954669073849506703004,11280538137644085665926741493128881300747168591691749172905,362234426345247027546482342635132528478,4823762508560814321296614019336281817205048856189066348460176141139830395108833451808665290480144174705621779446625234969092532127,2967427747260402916223941404964564476471201,588838196845802529345058420535390029115447834909633182011251612316236299787154522533980709809036720112818497180424193251059622,11010178381725551038460144660317675635588444486701069477855,36456595354801755629410195677711265721067488,71879662700903225407960857724844030030468186993863407579056510873483879735619844060357215019091765252627427778591746795497,90989004122527889765137558700414012893125558773738,329669233399483757972621903179025917933,2967430405716394486055687212578685037160431,24309140885626566414948165253199162035877816304,30506011840789780536677429768103921,1631361387635002802742304345586505555779840617553242098,36456595354801755629410195677711265721067507,2651891483907363076871751452794258922732095398019187717751049706031935998545304907977977473028480401849398959202381316059330795616697204189180,89161948669902673846062434583161526142196872488959]
def s12 := Replay.carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 119280094091107168044195723069243023322873147327387128984401720025205091935617298610329856496055593139843428028700191126639413739828853665977877093975687931568189699722924177790562178250993704348864122281097817036536251644022969898004070992624103690636196739058575766686563042247203023091840796698095071615461650549515464775985525232516077328303599509604936865947424486097568532128548064498588041126742069791422541052001719134618535625310942851230343900584604965100539510568471405306172872194006929610159443555257965650192615713106117129187273187966376701135312498497072282698503931910416128143745455938296700180363513343643009654245665460133339542459987289660526681775233483100587799508888330444614392721480993493613633014399798502697505436507269958694663594324169160079385045547343388396494311128039956846316616856381952417972657068143749355811898295551988020534741398303062126476583987590782386522934692127516573135850751292711297012483331733998091770504311520298749096472134340345458035572759432981203489436037673481137257859484987520104023237633446978985773493176488172386076614564565641434584840733229715002318893563295449353447547241226599510164449073829379854768190328008620442059413621276375340071097122813488054856700682707617357522722284577552534199398715138282385674743761406542639664153633149297061459047323126552536913154140623136831893913366285380138749937433731456006370056609267664626412895760312853981510873191461394101202143214769280654442813126045211804029402235559046344533694399011171911040691218909159098757110802515520033114400264510181096523072809019507084039829360856696890136827932795444859925786167094685575297250939754832366814497610998834943793305578643982006379438088971701752159323873630076637731617438200251596683010352000088921315300131135705725255110001263956170242096892957618066095405873709911273934481391253159441021740798286070153361640836325397438415528567620794722216313491598635030292808507453650654079946854711970069408861836076480976144113317773164687494283207358280202107936881135252825035454293225956197142709424051251581130458628465538241220586091131750818694714924178520254112623048832730554603935213990053195428909486114117482693884081571239811528522226049634858573135470090163099944370747427514671061512816789834817912042333440502806290021054625068565504288179047903070866939291172503371277636400429307127377283271067240548789502960360860933190417136185925036300420419022029049864200963555912357471347704845411269845522022971177632109482561381999563183469682434767461153521395529976295206660110852684051743435954791133237077071105675679001384726742876432633834748036437272425998283031060615950773359814104813300970088138022921561793595925564376514398027259894263315656847407463009334367606790321467831882989587413743684098388313428411723064551715542020940869932308554324167647236629916081965048114324740509326783945266903403625563181327256883491841197963952181096391283154385175256736240816954482580335742257396547637999785283315149475510462543187182834628289693712108122222068248164082117565774486179382)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1425322148787144018193946663018776063351530736443918292988120128843230492410517245786071535156017355820842591964708279805773338486847,560974005893323295350210294188207332443385481223910487374488660306935098229285991485690482562328286628195544780196219185113152,21238955108246061974996394473162857308385942301771819820082975293693838810701812279366170168992967907539061135175831844399169,368943354017554176648773764804313430554076334801735957279777016953673880924033727270537187184463756278372433024841379481263384642,4580747757537991202111882463059470193427741098125291199596537695486114758242615656602632516988487623742108449261043717866858326083,374358724513883893171387855007717890912350625964579349028156859884561813165841589815537137196385903891843900233750370832491849796,575782341462191963074526845169483987446649409817689557535374385869978162940838666722055458631065326196705366910808485630421061,375035645825925107736714616283143448457134912359934772996704340250922804696067572633662130947876172343527833634863994751395407942,25122788730616939879470603714605512966495125104270643704298140637676778918024559544174763722478860996843792506449644106144708696807155783,24759369368469136434195941810661510699318304423926984674157395538086459273967860582511668197121979214063411245646511017177941395992848456,564775319799793295441864087451818141204762026560873182125079718754077607214609345803047317051608519528990891365262475940440137,70285930354271461512782595110873421139280321699851621192231338301869008644513389959330260400544928243740566396636776998987,366235668769389318387466719702611200374939189220314261405587095488229914803129795998037212178502682471636699420386883805649152076,379774095010213609694001945211122351270624917127422740776536702815449745407649452360537087208308051505315367442659362183720314957,21238955093470309651348463127853106044362389918642490943776243472128196797864255767650091164137399794137520497414425989457998,45037030519720968829196016211464041817175176770562495188633071059016825034751643701361951180894466169808524879598298201172047,4626633635560179761584509775149356829723616086693830381148561258284305464696413530275444300607361412161642404088441727382460672082,560908582164411219236296926084836488208422496799849979181946713782097482396946493665033547632396961275148122331519643499472979,2592645887687988288074752839185657481848719346896193692237173046573244436035514996965099183164228336089842376046723311700,71879662700903225407960858091999402859551701390718671079837216765233080677991566534529720554676176171412879868105779685486,4823762508560787231064189718379907432526605417297748253799914617925018683494070151951068918135005889220227247341064774021671921789,334986307780572511162164447979157334142,233962301564917945138891001122389862528,71879662700903225407960857724844030030468186993863407579056510873483843815563263340772407449342822031447729013557932697838,2836760639152245844197414801101910550423791,372202663164069242732033835730715388144,2509281728609762736661042619282466816087404851343165703263355973606671328794948536615871860699997816588737405805621840938347095293050979723508,2510022013850457812279067105581401993972742389665564603996933439259046994550087754935636190899046632029022123850287071566145739145721304688890,570245997723573631058304554464709529988086520597863702323865452209555014439234559200769498993632710686106790510098915004623108,4671455213381805481500525659738443702114179283338711108375009423882207644825165384320782015401035113228078358937895797142965037325,244591987919657472651088220817162938638,37484250253795317373405635171952912,69610107143990921760046942683680362547373842846418908975081231959174193092595614702269693367075232743803743023894024530193,69610107143991196979880861492261755845881279096851804562879932152909041603256341133014823985252201146030116238976411085074,570245997723576637192810504971241228523250410949258743197528054862404336675514436326513516339322617966025218075305095469312280,362233777308130038105880238570134939930,45698086488511217428147931519496812857003581453526776407917719854291230825987955047187140391334181454656116091623321559476508,317875807602671001690005290620225955918811474210,8533845291507377377189439780,2568164705334340321406239054936105336879157661282439942078671777945688850454334208665819187421670885400109291681601614585238044280158926514473,11010178380629424810461967471664912011051232221959120070954,24309140885626566414948165253271219629915744555,4209276636240164724941923821869,68470285908741603910680776943058806399142389014446122322441937470604602485181447309262420487436062896746888900997837596976,32453885830529675334199533073869105,588838196849496918786504754236962176475908657506552917638939514930838713269212259169353739418385615533803040485937844217555250,8690643625126512489481628930026944580242841661699602671320906614001798619502568346978464054996025999677473796200180020,244588337076025294740854818156374829365,2003697565037893440706377970174856447568182,233962301564954213651349196349211912694,30506011840789780194377462024153591,21238955118096563524095014002826276739026678584588940439064718194402453988426597431998691049981804619963120991297518254008831]
def s13 := Replay.carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2704286754190127863848669916618978492160142261161813326369963021102124232052315379269985774723500250604673913365466212179372146179467547505826705233024123241503952641981244838453159268513357350714706541458801528257693328484479618118111002331878186377497609853718140434816498356314924414196333321436310787507406538014738612578850598251292381244039486121932762907686900314219513048382800895903298425640418070941313534162321681274026291964603914108190216276531823720005953863948725491563668923222248606845266167387608480883787024939935057093827642403379490240609829139913428282274036043300578109617911579421001462632534532728873574720831394041873434872532776136492882593033346414849319445570848875464930383397488618033899026516759435863615033042641030502103333534666725044244402969986295994418467489690234691509662290930478522702680161538429203364786225978903736275189408131778314467174564292363094279743073012285910687666832322421104432992065661656871900986215415175664522799335343128174281149530394514150990197930875472240348911739471862884622428865263749265413405500657371686053504197377913857408140668468935312281650600160188478283833407042431656593647858338551578081337029140852117939618421305543154641736057972349172153332732004991436466032038414182521463335199623384257955869837746395713279560717125106922572122797328488475059318757828898351851488571871946952441424202935430583615351847123648993890665219583856106529109579216893389414082313941017675124067519253087122141611147831126429445247209356806425453663440635077330871497367441921526901372327390621275092742502393716244944637896426651527607806657285090384223913310284714245920904827850829627282866986123124845915397959717138936128304693206232152691755146620643697494339563628726892048620675063960857736166413800961216998182462975119201440594030059573906587005952350389809943600230889494930430117691302949118996596478304196868225733720977233995613220304648665919895382793850161805078865747338193889922300806938354045229561907767690903731526781316599285155501513554844215542556894345081395030453825269897628021577889304007416955347861892948003828956785010419447975989684884470598341330204525284895020116264324880179749224593034140431182750703509098067046468248878071612041375691147609843751346455096005217155974212167035793995699115607230394665818708011744519810761718620188633493197308818077884796539414487272803749293753717380995950824829025916147088250590081059472254594743644355623801650490157827327438846317604722939263393818282913966660354204125960773177882469847113028630660915217534741062630755021970527443444554273177364845169771458905942310412600445046597848167754636419848857149576832839419386264532365215121616998865096221965941552332962794972026717337012576703338220139935177802689607582115146655351770919288301756756485440038295437382499923785037640649588928139631495908618464836213132993748988415289106439448849791751119732855995615164017493728317496875795666395451559050309031834864320505508495262127959818111716)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [69691372300930018442830211557896,587020292931629195391215355912572793658896179779477379136876018042492383628135836726827692554230393319032845080440063186283017,173989520327447048389386343510241330028152000895527550876529640405506225743854973029425671497537672936179045073896097250552162826,71879662700903225407960857925125415678230601203607600285340957811896789868878068882417094943565260094800336897561866643979,588838196849496768039420998011793828808087340004564634177564333189148601590765511346293431839260293768120294653833618286291468,8589247504806682855256205837,587020292932860959005028575963936268442300251263595377120127455294388102684688213224617220732636675128387380326054663104342542,173989602989729745947127397849936296033768663001963924568928231909804814809576939129179519306195591578886525619381114757259045391,69691377136633296910143003404816,69691375925493147428529279969809,21238955109477374668633723588984620898774373512557232010501044518551234193752808679595374900405575730058360160368714571688466,38313243082525767351176026633343068502338067,21238955092238545688883138040639561020323508387557045962481214374027157000330903683342862538083705288139918383524427881097748,173989768263812554190131352266060630272183602605833205235631077906889790135525104637470973981503955457186474935752877143259982357,95651886660056781691365564048944104367675835945231583618501006878215322748132819041287716644588442789865270683274652853265156428885659855382,95651886660056781691365564048944104367675835945231583618501006878215322748132819041508413962136134963409011773164646345977796336944320457239,4565710882740462651423747316113403495784995033469683654526618181411308605434474923009802287539146157963470480650251382341268253208,21238955110708687362271051064368340901903861443965973862703089726924839053978781992911501853043166755014668877423036483086873,128624276910164540265896841927230940761327327914523,4823762508591077523778936815715896188750665217957879084279595075226010611862652596885672977160343274554793219241127874396294326812,38313243082525767351178093281168873294506525,8774372287066949567706415550532716981508357099474609224961012928596487674279213636162693453715566157037433070918150686,21238985383766180546098026671085557818868990930301428847415625005094711114082543519885119547126550549787333883264035788532255,173989520256838653285447463640962014402759667814868844630024597142477746913762649593199114721159951470055676555975844793034058272,316485093418338085545147916445166192020261245384770423733616652332983097293305258447857331385103238765869191330376232,570911791224741243513593725497485866,4762839590477077920184781203591607253496019641715760096630199443997168494277418155967987572534306261023421821294272897348257557037,173989768263812551033635034489532889652174773701029305118028840516216290984745898847458723821487725834522775614400672914263353902,21238955102089498506809755455539146066268805438503683909231034410958360651000571700979612614889350605728513036935060294576688,32453598578868994207128212440459826,1686018005851772021353892947291907889108855088849124086207740532514026522496745399224300464608432508018518163000558635967969728915958806612126264,8358189197844434071128024529181982838762481361605050465060092888403475342055560632444656183470434523958167872531966529,11196297258387998780161905753198096955075472121,2592645887687988288074752839185657481848719346896193692237173046573175593462390162114040116793868068294484503000218970975,2492242811782185520429393987884738992216196183357561461444869360803339992869801478959835464364374882899084883605062256073756499465049968061377,173989520277012480458001410118524158699968175225025484610002544373052152083473648394400252870510855086615667902361127421611191237,173989520277012480458001436997648882954404055291208553444658563811452055514097033020676809242840030440196143922637196600258178000,66682525771374137936830350299707357686988945133714172933939391819475414587600133820416507240873824158949196257233570212817,1366739494156714568176658648954740709043161,249905248999724490434388735792883870682,11224063798459047907844672250262946630865999075430179158166876636461069465864562900731379097347385507734021986612132114451527962582962092100220774504454007801,93839278482463632632280464794094745440434801942992690553051011616113827701542402475819343138976293836511247493029444347640102972628114250354063973364661861067772,38145377675591624334244658893242159642091523322095096815402849812786085558975004321181747759280293454010236946497393328888777757797375]
def s14 := Replay.carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 795709067572551433828394882738311255954284851751107192133988058678808292407691021760694644724237926826295656955065112466561063204599777824356010820087052605540605809133461327898722243840038886081917463127310877723250884161631077284303495078762313852622697973455155230385094878902732108350272891097131093921978719185220341083721702500753649229645428385781005809169364415522909590076011133923147147125692196190677154046566887715270071420328833676654166053578972688634507510477991787750452829080106991784221729900399445870244827108739754401956766612908703113730714262760810579602618092011543766765171696659992227209372049551192555095789199480651786009586039642666413231270791304937044444844820384619229730520783066299624896435324919259015649074466144345539258842834981914714352448248551163284475655996457459867954328739498437021211290999214677723475578811007457093731655006842055236372582502077413106364286353754741541711253161666297293751828597097853408738899560409117415529191420593255780522323809617622142084099077619819016594641192505816783062666759281756502011694240263738145502595767789221127015060615912903371669853325398282561378520565738895078183743075873598233442917201263026895705529433023588027943204757625175188967715808201941047849226353739882636811824658846669019499446815468738078392728657825591072320248777254479970138084187095702608204488255660762870155104286912222835546604336861045561540280726837331532097670562929095284128353774445149412629465115161132324463160343909517469521817937291181988426248401930842882353340313098572516227647767446462656609049492952987138875039908737933389668224338545530877498424248678006313622918160422000377287642144488664303308869287421188643224576216824379054918544642647720447286707159702334380400417296255710266087149445093389870122055217517418820832514863811329965775901283966843158626681233795662716521758544029876324731437333610834254297333723436740112996783055866782531922316936814151287679207105450938645238606359637654236534840192690359346030937768067148774137156299090539850652373370514211309849577037938310807314411339141418055396924706738794743310803953244065189071381164126087831437136295265462933736172574881715143559148651567130432964946920064680025609695613184041623664868551376912718171659791168025810856960269754639465895499411845424274774344767434404674326523468865099830459965951952656436644079000101930013474115302700918388743858740953034113776201325204522497650073550140401243253635848094172251639637960017340770297943639520031195467428967054206765825516147007533242646309271785212206342636300436419650592606694566626631168614354608652602302388043643484134163423712648979569007438075591655226627721152887394173896665988897476664006004199900850553695159759811527545786744466496494603672663980014937478999230147909697318473084256106420272656305321137161361923672531595023175030303169553585416653535739722303500850807044845934729968475594673484953015476640958804244889769960)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3644650234838800511252675734944,316485093711912632821625102439655454327236248400414269071920537911761310165023096142020462235619705242060132932758945,11676239057756800749605964741694157240882228620488991790004518674835725322774792690206660117519277319974252246553986567988386265571634601,1425322148787144018193946718076181862512482002157113967819478990542909740562622536895345296929636076380975575614591395833023790427564,69610107143990921760046942683680362547373842846418908975081231959174193092595614702269693367075232743803743023894024531373,1458063778038830168994651601169698738722131888668373286556271076906750345949517167529691379365445660324582569116578813825204437252449989328605884757159423]
def s15 := Replay.carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 497653027648714948324013768768638911082589068326295686693623809602128265723147768599583958190024025999666952307876275492637903097308408704493742753007244050481187016661703478671825486482715086609493714230352488144808233477835965055072558373934507289948696264616684943119974088443220623167463397228177125599853066876979914686744960740273359099589735131554386086792497695061491052978637006213671260902057592668854568222950170588396397911223601537288240748214898366866525763459085144198482157958801055895241536487894879397469498411190901910973049593462057486683343788805201416181711195111857346155809970854962654743250824770320124426958931561092342072473433328740337698899711560675959465307149805021964642696120850931154473365154026956068125224582503866709464007909924326547914419545432599308712486913389129820553191006329676660272787931061020559098110467332197893975161038217449385858885954820381005336774100476681085888412988651952803892913572840705413559365970974499577332102166805280075551596522091540046262961601476450085762937867641035831725257578764926217074698154288947683229864088918478657523257486112718861047725167444958426052146521478074428370887731637396028459247902518032592476798529118870883118701690641639346627996098888466592188049458366760616143483599677775702039385958228612828744520743753044523712491055950137475975516704204980018593837126799187508425126467496711053448421001553296349912484446693606173172505705629138094644861972562800615896622995502436057546491191990813511327576473502362184772068891293800733634182459711407382486243437713485507993793218506009361345697101633352825086459225178089503359770005569223450297986739611598868877109221712207817375827019308841825428026091832352484448019544340959621360453310594431307263046399336280105220794102372017985851255858325225762450357821147132126639683719873495101174326354142080321399692564948883108959124099033218285096566744038252084312433651266674649592592123080517667222163974476770823518974484845643844427613487959361512724930568103030862539859351679902720263774625920781809055623088905451265673809327396273567199575508960027471756823340151688327751618566709451629773531769143337978327742232826786499109950785237283624401037191281808655277951811455305852879114203821331447325707351483674521805364017560322278131201395735006957136257344683250864571405067416427688262165222284340574487047230625782996353562384814882150254476856660637515293929442613447540918759499481216802717154643062126839166335411940514274216880449629153045670398306995666723255510232327239391241624799602733513384147987579609981923412782933412693066441402416816686434249700417735705229078323252179682935340239406354100180423006017231785503020829006741350588636348159571564141493999087304329708977714444053801289647592)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8774372888293850757807721890239749759578636107649341745490296737485820778266999919527719370787656445414187880679583387,271180036964455537027206124799605354141,336186998797245569003088708793368965634528194508725932507495028132822925139800409527032913139958730212693455130439326,365738503444541428412297988868476675988337998961575017508456248186007216468423317485593612831122416943298426123169439,382976881155464013067670068912289507028060384892403650425683626550364719743453347128087354317634567536151325868928672,405140509640935907624577028968620289793417738232040464176404541590252938239920528097007879086007332584105054113476257,410065760415485217526111908981138241519052705640848645009898078265783653461357679423434662367867947039205882612264610,419916261964583837329181669006174144970322640458465006676885151616845083904231982076288228931589175949407539609841315,434692014288231767033786309043728000147227542684889549177365761643437229568543436055568578777171019314710025106206372,454393017386429006639925829093799807049767412320122272511339908345560090454292041361275711904613477135113339101359781,464243518935527626442995589118835710501037347137738634178326981696621520897166344014129278468334706045314996098936486,5497684389614376077782717022969864330715781584040725527768421775201469554452944265785469670375466857770341683684322684585,557335938596333602010958811064918495677150715169210537076396750301136638992720003405435170084839449126587613341861474377772714,285803329829580036330057194135986024113,570245997727271176940982136198540490980734775798182508346558767563746050390691002568020292874768623147464537647734062265249461,313496052594897734124073417032530444457669057696432424847765265298830871135767191876559025516077627343373787025411457322520277582702816950,69610107143991050195969438127685012753343979763287593582720625382917122397570620369950754322224484664842717190932471590583,173989520115618166283220560972745881850380247015865795606843437181027932481059560014751230140579729923368053126373373252395445946,313497732836795882549539069075684748837677340671531605194260191201527916402459281340302486011310410076469603043251563722961019458314940096,11676239042864283797030034108323711091657236345274143519505458332156629308586072961877730554866275210667562927375452991689893642439339714,575864973458293750283901785089519782361791850754455133561447569622236785901023082766027624628060197887229743377517794014899918,11676255695807712608809272955193372115194804192533152297180298691188380403597177884281868031018735305074142870331913603818143883309723347,575864973458292547830099404886907102947726294613897117211982528560856045723786667999464803856195981870820367382159048828890837,4717485862570316544307888198138094897995472453226946690737849785948059309617878336605420759708031909874400870398849230107847012056,8412366956364476480044908209319680307744466003101940454228521791834313209491369297035350799570901282964276986018639577,173989520115618166283220560972745881850380247015865795606843437181027932186820416168500569335777100710508689871575461793143828209,362234832399535420818180432880251023125,2592645885283025596787492436601508913613709519965459712212004381544101018020924946827892924966539667229778452669595234258,2518213122853909186879247024387393824687353281910903745684410852344570103746367814352803818455423031008683505273025627646974956344207697096703]
def s16 := Replay.carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 4734497225925516268700442728652980469722818061274812968736755719451162480563788239627031368996325560279390161664468526396058973797109857728331558098796462364478940987903544265254330419284109870872501326665554065525761700349180833840438657787353417847299570132336447356221159421194331430011930301207639489031293316511546684351198675027787103500187745895872354895251102109543280198785486074561554467151799323083421051975717853737563196273636460316320876133704960089441655208431082969583967020578164987515693890804433615397891016008717678001521709430201347822804122249948050538653025643016809999941461522314271742092916081461378662854607062801331272942164790486027962820916610593723793267023970950040074756011204073739610512162121768131305778027315802515953730169097806815035418052897874671805734630859945991376737096206076626408952795424125926022912575648747102434855668945355139304044952005186591881829204704541717092340612483785255942456767468525211819041012731051840367050378995253739028153852686644819100406290632871543539656132685390472290999655884825091519332894479655728516414005930692041444118800309505882205224628252053394178203865535981558744385280561187615781723891085456858511182976277263604495541180267374748359033283360971288347434369119555478953177414011275663882256729195176710688603419944400327363824391836351899331356560150815987151755480860940411102197210958903147608192657397463868574271518527838205583949160096879554670291983489807239007848421403782016299315197595513780537897427234011671630941984798882067435181831211734013196160953742983378705469218399841766883915526574104268524905164577734148714167696102580186333282841839213657092786137844080623523314021503519877605483435071780056623477184593120682415076744787186646202018486305377658365975454214286226779668385047421051423707797324932566607227870612315424199728031011274377256320041001498647162434794281177093811680067603861595524368514141854630265558919251896303346497516165711925786035093339827197417502741726873008639524443820633510898780173718267798316327739336323314707514543762417587091085758800837847103477162942543595297224580658768532717647533439003677380735441390655834368931656006020719716642053773700428896197969928290010430863393121305555124877861153400303144445389434619997865764236380095362702885577165668434659550811236323323001446952402510509372446756307724466150514328981092895429715873851966182545388830572814447742459727585342265490703552242594021536326774594258553592357990558501996941551154697382419863152747007055899326734333076649387708755973786503376562991339166210302307478244124932820352067276851823546136495708634125714317595161750550853416082571484544486415899464243241353903504933195589191226175745513654329214003116307420911242665147464354029263966697904406386819615860301855735479238275876355849559911544110290629060031858530458209177435231556243745020960798450727753433044557508271013741904599382398623521774195451434834941393714448404172158715655452017488704364199805432)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1661573151674327888384625750244230210186057333039257841022972730079649539174742503936427850799485240633236941190281776202402011827815793339510830,3039019974359402807226503953547476147377692605972096636374746478692027393825654435750262633486621982362384219223138832122202130853938,581401317196908925803806299266553619811525835170380871170678638128944308952463835979248917619758110665794081182928951211831347,69610107143990921760046942683680362547373842846418908975081231959174193092595614702269693367075232743803743023894024532020,1425322148787144018192142835488734264118314983553972597604023548453524266875206194285169940596554359782312606285573907592587975438389,173989520115618166283220560972745881850380247015865795605959905810498379789112877528793382259449287407208264961322556355885772854,1425322148787144018192142835488734264118314983553972597594976076626202448231022037591129997576117498391453697592949895841548465188920,1425322148787144018192142835488734264118314983553972597604023327543719629934371494803687794604596078982211229999335770265202012041273,1425322148787144018192142835488734264118314983553972597604023548453522620566713972305209417643449818764972628296786680428184394117178,173989520115618166283220560972745881850380247015865795606843437202420496209710294393997969561122824131172354022110620547123621948,173989520115618166283220560972745881850380247015865795606843437182674240556487650190051219109297573076522988183667326669757198397,1425322148787144018192142835488734264118314983553972597608545903822380501794761698028255198989374284840603803063542934969170002030654,173989520115618166283220560972745881850380247015865799225567122186632187326105445036232527997513345193162099807048925318972813376,173989520115618166283220560972745881850380247015865795606843234974838879311704537600167166885731407115227153910385200453428293698,21238955092238545688869697384368393780563994997053930127788502224253084119838069686587791625822582301868611473776191960363075,68014217538422167622662301924931967733541990439191433271789791012573747134529921514631444118014938025626585817150214221892,581483949193010863374993065207798336200333290559651523925367084382069235126531729205541732916797777808434268679730492560486469,173989520115618166283220560972745881850380247015865797416315660445472443169639205261410448598424171933202386382416137317737672774,173989520115618166283220560972745881850380247015865795606843369789389590909101149770313614435524947496200818743580614132135735367,4565710717476470450705101260358322420380463334708182423873412451219929617441770669606556643941567992983204493086792033403842703433,45037030519720968829196016211464017370753985619171854450411255898709757262021656843611325295630131011920934385047062517493834,368943354017554176648773764804313297054886589744855807590920381356666718255001079979739065494363267389639571734807003046132953163,564709653984955148680270442933713690054722691237073316099758164066443016451141420521723500444819639632693159767761036849033292,568345461813301515974508218239667811567371927168471323198615207431680377278692737798491768959216757584327930071619771654320205,21238955092238545688869697384368393780563994997053930127788480831889511634729557812514961596110080312726741940773155063836750,1425322148787144018192142835488734264118314983553972627255845533628626312628011328179150507388800998593518202464174655339614710116431,45780718484609998503016920933000884790560940887506670822106485793393463777162507107664663157374810707374474498575213795586128,368943354017562796739891684669338548029431078267949636915560893802771347978997083827057392789467474761339637006904906234737045588,368943354047845704283759435780525139502416945940859698994693574509768341953036156369643219772088547055858439703770773167412457558,379097173728463922763660854911908502674181241871191058522905780005183214906425898641518126044442573831117440720475131950965829720,373681803232134206241046764708504042315906950708347666774525937074295282664618036096518176032520426217645973511566140599737364570,370974117953677820344754048630589969689239448930922079496562822455749692845679028434114046748834072744691371938147874802843627611,68034393828220108870673939560903247522786054083181615984574197285565058709434538805040151435729080032741906361095500705884,568345461813301515974521656708120878392635271822154733864283937304663785193861069852619686769330717774417901082111500385103965,173989520115618166283220560972745881850380247015865795606843234974845508298959982812927046038737231056539149659074036918365827167,581483949194242626988806285259161810983737362043769521908618521633964954183084105703331261095204059617788803925345092478546016,45863350480708779577885910346538425235156305039916606538567513288981892745468990043339546823441785978189845160781622722801766,173989520115618166283220560972745881850380247015865797416315727837110784741525777585028300448553610852977564214019067206007107689,5497684389614376077782716822688480174983799845114155268006886925129335682831980940372096523357020960806118556265435213931,36649322006409046432073762108410053951310065861234013434137768023778202599396060223622952143281928005267719997775505132708922235400300,581483949193011013681718362733525451297356832811655553446709894468808535359650558811675479842894887568889044946645808389927021,67572550599562952096308211660572504147290824931585552173670452916628172339705663448174804281822196272885025749229361016942,173989520115618166283220560972745881850380247015865795604965959968511845961522284736601652971795911658570488702089126611739848817,581483949193009811227915982530912771883291276671097537097244853409034733226673134320654621163371834155001871945069856039219314,564774613715842256052796603411786702004031723046342310647776209826551552362149125828044224778304281776250869805131902155337843,173989520115618166283220560972745881850380247015865797416315727853566633832760911597490233448656340457435453720328388762124005492,173989520115618166283220560972745881850380247015865795605959824929012070261807307527393683880310159394143703549050734525565481077,173989520115618166283220560972745881850380247015865795605959905817080398018349809019419524646835642577707801154030499159773130870,21238955092238545688896576509092627845586853041240456628109497742782069842168022846571187736929212027766901138991608565444727,173989520115618166283220560972745881850380247015865799225567122186632187326129390279058557510925194365461323388042968117756932216,1425322148787144018192142835488734264118314983553972597604023548386116171478800017143664128498478788936265970825608266982408952328313,173989520115618166283220560972745881850380247015865795606843234978136919246193174260222745934956249123050886946359496949297688698,173989520115618166283220560972745881850380247015865795606843234974845508593238039871111669224500485707493558594496109763855757435,21238955092238545688869697384368393780563994997053930348671323875855218447811018297274418232177866898226612613656233327571068,581483949193011013938596932153760962939288936437472852123017071927413130636186617695883993865523765852668953286432800926445693,38268561107775733452260611864295655364472639854792165604788821385924384059421301551305275008762429008329884790454719978938874114191488,570163365727474699621643903294695354360584499584867644105872964782662870424817036738348263034744588204445433918677557530701953,86955857102542778527912106437252594349446243746160058592589580480978396291409507494717061896550487693233581842885007137140426274103314661764107270729858,21238955092238545688896576509159446701672052080334497277268762472538482821860971312818426886800381095525289569458301024972931,1425322148787144018192142835488734264118314983553972627255845864831571118572885589842690718974011671908689283092040092389160754720901,173989520115618166283220560972745881850380247015865795605959824929012069771363834927668768551971733667148905334426455425071296649,68034172191935254151728370491302684214958400509648219616436690076414659827249574133230462230481396305091426823813055230090,4671455213351521342193099096817745782142023630005011165154516514650797425388927990351136592381241771095497575714929496172009730187,1425322148787144018192142835488734264118314983553972597594976076626182697354980587964198413908742332992637588915229510123529806393484,368943354017571416529955692438410272334725610731025376859867576221174745210837924471352449698719056700545338689885786739650441358,570245997723575585045733422294355664206208397060704756369405823889369834775655841441626404585896674312592821340644458948046996,4671455213351531193596543633745728967397102671529342850573322372875518764939983388877347599943731372999415022851522971166883033237,2967419107278430314271948121839390065537174,173989520115618166283220560972745881850380247015865795606843369781161264187594345641170784600754528136291886493819130275159978136,1425322148787144018192142835488734264118314983553972612434457890436710121113683607544623137717783875337804656090535952154855173370009,4671455213351541045300583237448019571484689576172851196099136020022729650084799860680988315642780906178635966800607210832597725340,21238955119327876217732343392054380923810276963827166828117406182123466097104026544026559760975261844408575115435318259593385,1425322148787144018192142835488734264118314983553972597604023327543719629934371494803687794604595414368213337541399318361671871869098,1425322827691866094806383929313373585197985188664338568562123007762511524084994138809110792128591407864059468032312347391174163673283,581468334658167633681614846999837205286957214261097216958699598133013292760401585203534698805748454941209454681589291574997188,368879349547960068857082329375143506118,1425322148787144018192142835488734264118314983553972597604022885818466879584676423407101349904035353629804642468498971380083467595980,1425322148787144018192142835488734264118314983553972597604022885818466876169933079356747014377365242790836219650881157688118552408270,21238955118096563524095012635527506106952148546817327987817175613775956402617669862640187055857836885896134666444792722993368,36456595354801755629410195677711265721069785,10614728651329847333342098996083550396002720321619023258991533490075946079690425480565188531478667615557174406820980351487212139333687331670617862363,1686068989227249014434718214148574752374313628481150863268965866353365203347756494926409838860143513403787426520617223232504077651913622878793948,10348721926234308461267340090510607944369058013,1263271719267635069261887133097939809644768,86604320733780238369917070433434144646741247832290,25169053501195311285813920771131333382119327490635501404149334283375152729403164907020182358641575286161739792168449609926822690088399075,265862232723678545942227750459126427877,1344011896296258296781063657258440197182714910965084390,281815078301197519606194828370069696744,173989520115618166283220560972745881850380247015865799225567122170176338234810445724363845899191196667461765540046795930257699159,69610107143990903405333585015075757875295594011884597850982689173399317182115544968072223839370781902874093240300530151769,2967419107278430314271948193896984103465306,4671455213351531192694648195432080458022445460080807763081184411088383331192509006750634941424100953177104091881261648381409866235,68248373809843510203757221756370167411275552619552575514919102045097794959530383604581781776625982345956141032519103525373,21238955092238545688869697384368393780563994997053930127788480831890320873193252766012902337547127802938538067928612591481343]
def s17 := Replay.carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 144799512582281589251861721513650934902114561171359607827069337314613638304465759337024806560733705154113123840990539573527522904488975738017386955128834003247350546496886626822134901544112526618832599498777100930703853648574792478906343701412398600898372724358705102035577154830581956931943693857702090947449383007363499715376613127754397114493091146288917042630149478965748180345691346165096668662576553363159472275156541168373292135234220272923272879234165191868521575865030666834687679852594836598379395325397420635653450409678686553059186619647801799847103899407323851863894217903304279329823206495054661376516243517646239304458020605921907488239244705973529352884952454320363065457102027338664266313820475361469480704149412530258605338130374801481793405136147609634349670755926884195252985575413874283990098122705375887470261335603286144004537810599166733531464906512756980083607840927963922974799147060693857494901450384926598350852198863437981118848344134901732293171106048279942863280763136154653451379378826266260120411716519365715469583033250406380064762714468625733055550114204027288261566279701843092356781868362199493305294648435744876182473345079322207037959970140221291701512460965606224969484224654492524182946397055807338664244328339148961978390276084136849484243736942708001617032158493157425254257546327680807902544103095216660207700879509870847350426432077198629437304286577546944197048714454024505053570535497752299368363589481097189061193883485832588734425237486988257498541563074337239783996429450890915952148230336051457316298738025870123331647728964664039994728665703103877473378904783616410284546351839077292553862709034806121518466380171298991964502186797705387603480016397074496702560073343808272875101535400033505131303255196715231893398788733637226320859837107612578320807870752021672791384458153592121258067466738132481188076497807579854758523200291516603088370575441264607490171999755669088766716692134909394229078706053475764579032786551057862899138129479120297301204461188269821352091705988760646685918640633011672144949385052214595438266616436426048260582352644064931688472178711943917759966700535319367493276463186542523997365020555695418376406340575714093072368739429727045063686951062394980525692045205438527417125793601804909801955931256633414356385858304594249030371970820060128079386015816043111111163542952138435654744043058871689899058509844244496424825303850488337863294655843115188178034549066887474198497403579955221331465412359137269211644050037268831812634598707322297618935895983785372313523287418865997136771129202750867450026110249344158042738209878452061827591599030469240111432795872310774631155447470459004541264855681189589384762771976504231505610534088307402502688193020263148400341664352797809141140603069118418918640414620275530563643357619692379694959461574891817637849719107175747550524314551427658403079984033699259292272763911367187770384638188419434928056879330290001023756668351551010651043001843803692801638749091753676585133341673681147810667154846406148944370538332750130749949889234249077343896309700429593679216432675038477576367937773271309056959172417058453271881395111812974160587127099304960657624882796613733903987504368222911888373454828417231398379726241666140716802254715572370762453986677096676)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1425322148787144018192142835488734264118314983553972597611260885260759635393864514934315292776933124526068190093300071176419902861877,89162127075864260549386330313778622877701067878970,1425322148787144018192142835488734264118314983553972597604022885818466879584676423407101349904035353629804642468498971380083467596348,1425322148787144018192142835488734264118314983553972597611259891395799135169662360512338729265972191660466871931272663717470005211711,8301548813937117007260373409038026393917679236403756385474917216634872117009033392190748175729037457724508344795902564,1661573151674372257192271579302419536845362743831649109834725581446740852154340982961749404491112754063348762562530553705847188838441249444835978,1425322148787144018192142835488734264118314983553972597611260885314679528727356618918409129461264888570948124419141455994178716676853,8497327532225452075846384889535614975011669190903881573606285299487218047061160157416212811182996882314766277622739702,8470238652965430871387943049466766240520676870155436579022070847771799113343255825120865503132763502811711720879403767,8416060894445388462471059369329068771538692228658546589853641944340961245907447160530170887032296743805602607392731896,24759369368469632155556748059111190348396499469603107590035037726085789568155079987978366555328983562888441911887025635516091098642625292,24759369368467896853354536754203523779369849730928806327772745594600862436164766852645742542220411705032873683026640280911000973787378446,173989520115618166283440754762486807311047500113841820697473005497352184245792000864026385663023462732589159386255503139163714319,11676239057756800749605964741914351027889624720818361541764149680091365562026848770120342070318989602748086540201570390065098404109857612,167103176889913372233086054670840512379776646958088312141716530658971519246063232181264806182248415583010376098725727577528255808726947181398,11676255695807712608809272955193372115194804192533152297180298691188393890152932011875941973216362643916861574863995962926743586838000474,1425322150522446220405853146229686716516081858589259672802907235327469594714696513426843211507053312917347351584294245951769269089132,1425322148787144018192142835488734264118314983553972597604023327543719629934788333590803316374067554395747881209909559173987428316013,11676239057079879437564748973913598065837601990732305374458925194755417000053733929111981256864997942832948320638822099539817875902673877,11528761021150634949168162292659774183934168439169572481852620570090132706440788665443530172344151494900013804805211525560725172729742815607464548818248381439]
def s18 := Replay.carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 33886461202789853804903804129545892052583658249102360835381483734960258014929915484954269033598846341262363620132073341873559218871204161968717626010379461871478419919883649239978962876569289188896595648540088260649485450665884644814163550738486237769904373138533123495418384374114476382360369290531138093567853905614763296651883720274162336366681523466564832980335557737351565284027273671410138757308492255214062595947114902476652487085440128997294194152483456439328291498289053209116456718846767679954134355330519305082236014860540975954225484037943605386964463053874805781283596467477722074750622882619308676606789850650192375733915361199063523975366757207513227901183219103903792237028884505111987116404367454195044162055041201055447687492321538713111712115616676298375607243829325083951865153554903539159257107119931368281595580585874279871366706275424457546132370548821794951844559148582580552571142025843725285699524788615793417052367651834297732408579363159216358287353097520456646835055885900365787885363072435825432342761602976209303504057600066100189834796805968331552010265461185634873598816770143428524579193638305305967681091318653482801494429549297355804134448573856203296883882042330373797416340332306395563909840914751391005130911488218129517548401991942799754265733883060939943516042537550659043526884586163122184568124224477658093157810361957547423861187363177054343986585784705504860082865376844729316065110047986164491372879695062729100345475411267966566578000653007733696454869900439045777216005209904921315919879487896210904657647841324776541858271553410070037366854622080901130863499269503464079269572643822964583067651380795179802249712828691515724039283161105082151511025548361100450167361923301925524497015122965264423083139292755490799920859051435426759387404218747280958120007739701971493110104919398623529447869322220075069374201531519055585398326423370620266309201648605167928663532091935116024421359107351372739348258731938962625672886047317647442055865751865637567996691102497978969452528980314653995293467157959059894002984498906796483433517689452766546164492792910379388113778608817540953059634641544968143012543304549518441020749743248466241200159384536285871329403651140235871694520503429656916305290475147313269740515506775342727146644308976129546970214186513918267435020452741898529423361535264274436823342065371603830250117039007570863697867650491635252118028941665872229225321763958974402004867287761126012506700211742621524986001263638926367029435049194404642989401141432011074911334144096128226326720354710291789894012114122883641865713446481965229027580857317989964313049580560667451551165812946854035157910294019197347472788278483781741938831710318075584212061741740294857586224069144329933208641340653720309529750807555646049729711824763052595964334456548748187262986296965765533806258006152301)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2592645885283025596785851731539171804793324983054723768109881397522312216963416039711209393406672986676023391465764926515,557272774336064851942061390797030885094876308715595141368157793074974731766057500755506877808888154056115574882971330476618823,2592645885283025596791046719029281307990814836084525846930703281869287522453350555617426692857551638366895384833017623624,68258460723429787190435564823480431347326138635950551168485390916460050990378631879434033481737447936098492886272109032522,2592645885283025612470626945976900164345643613955584307135567493406178442390279413263093785501626701356543597668083020875,2592645885283025596785851764934339600820889881339622383893226969800085062722774932640760939768484545966025735111547401378,2592645885283025596785851731490282443916577405190130155144777828772401939159208861396297722908702498469818326693236028611,70971840478138296606909948640936721168399149801071883687826982193450118169111613401653759947509964855215728176692038055109,19308078936250845174234606240927613781848452689833369132165084392287469793458709453414287975551509310367507336289568475916884175644374220,11676239046249138444905314575924892221045484203943895111026214584879661238061014871892699226103121105475452017074025825849052517665715406,316485093418338085545147916441684868642151281193702371832355869688927178305867676510819098939000620410792807625766098,1246930854576904924834013130487821347894491,4717485862570319007384544314234594909582553109750285289137174749671766437830997161185821196094509623848613826674646374275136730337,281814915784429162221472339613041866073,21238955092238545688869697384368393780563994997053930127545836375371483912959428211824237247914701426301673206007843520624108,6419080298532974272040310354804226334113001976993873496299124083939513293006391153819165957190705927086996819504019757638756064905343392286165284347,52585105866556381963453789046460963255253135510978627551781902098346830716822889125758970441147630871317510510697572404818499573870530094244068384159231]
def s19 := Replay.carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 998466580191582013091555566916874785584853795660702188190351661505904816569711988039636936735969218673827910463402544998965102642698975319700540170784473533781525558843525672810923754303645056579244368504474405066843737106335858665856480125320707425277400085832788956840040262997242081806814642781303802765653858611762351766967110983605820623391298967392866534323122623769548675703722939817750789085895145340513209674741535395012441215719348532116479700110647801427822931072351389806906756824804751385656662986915081751475055324973143932064696816832761507013572581547813450889551747677617350346391769100504549733914600743009620571764711873542152815143657570627937656939471346936859666837629569817200721395898049450576508417324404236914652321062910437656219628162871615765055384215130941137181890951470371273936514788599355976771693373525918685918311506492864350540385091198416037764897618465392096551946618360287741877709070001566570042893488308981287172689914971676570103443745295605012100398862977243723156798575465699674277465623618020976686208001311342354390883380931740970672033119465365441542975171010058930502869982208721142969383614971082183414659839276490078355902007877778180189761700034168990293177592240991746820017135309893819860386572323185998476254298397807614584790617118170725453638978628269571676595204292525774000367933902011134239054944344894752278895635434766670447068478597577673461637678088869489928884508326334678841290452180347213113054570122587387263080965967773539245608262196928209967743758720908292292480814185784802367967775544428465955320415502619389969986025932965512779394041165304379232830396473509435395662778730051900343681510376789520970578340771734284851568908875400921383585272134544130557555726428939408055738853079384026750734005491868793501258304137538444740883894402934872980908774756224859379423105370838665332214216934270066982990680038009472974928752532059370084400913385905767899198286561303383337406667792409493631157259986925733521369529034588145600087718381822697106588925902981799930048935030477597125848538693744662815638137849367563467264199197565086073113850521220042958697489830437435478553891692310439511999821711057676328504483353102208733344846349713890079981456497127203165823491530903175346177561353294302791227494536875346710043771643713018938096469579050262130287767291927899018465137441395315129807230674611482386363568990962920963720680843422461383989678697801485371241414968565722160895441178429868794151540214160009114147073836591423771427208833851838029732303184400969344326256337614366688961290343893169422502778876080131421314585533272988712317755295348764959998913684960549890557079551414170974497316834020571868132268359372291410448754148242766768662259419022502692154924810607030855671313263146601547759327871188488271198664064049942607031528684505746608595057006542699049646926010473823005257905904026276)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [38633434255168223333147939018760359941668857567590621561150027851611276714831498404954152971793652061910088136397]
def s20 := Replay.carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 206 s19 13824 (Replay.Compact.unpack 206 13824 172337512270194565528673674337992040018633643926117293447126965256260692583985937914977650835487406116786707121673146685565543428698651924154636482678877421892061435393098006607604157455683853962298514058881315957670601846600733421820095388808004895085969863574186853921368033822488124736170849164404448892215184933712811558213991156421145191848402732112371890792204297722722889397562325278259340582989800201317262715240767872857655451511966787368766403766510865767507664483301010205734599199648948711048311895418665154633191834571562363597542134024586423100034071874578854224035006823266490912662161921493669489095082540546474108976035218612664129488322454067553245333673037785929401729375820523509623626993049852355634511974822241225687339131134863168713931401478480044048018594392372637358823127595880495079832356766980905020473636634324426969130820752879362614391572556498777897594660618896239591783847130177515659205557397910039397775126055776977570700684424212035984114099783775968456735591547154232619193271623148038919216756151080176616239478752175153727148006980892903634244746382631218575459146846349607519268229623428927070399021606)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 235202681505938093380504814702440844530284376398260305451257995675357455319656 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14029
  rw [show get s20 14029 = 235202681505938093380504814702440844530284376398260305451257995675357455319656 by decide +kernel] at h
  exact h
end Q7.VReach.Reuse27
open CertV Q7.Orbit001247 Q7.VReach
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertV.Valid f (CertV.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertV.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 235202681505938093380504814702440844530284376398260305451257995675357455319656)
    (b1 : f 1 = true)
    (b2 : f 2 = true)
    (b3 : f 3 = false)
    (b4 : f 4 = true)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b15 : f 15 = true)
    (b22 : f 22 = true)
    (b26 : f 26 = true)
    (b28 : f 28 = false)
    (b29 : f 29 = false)
    (b32 : f 32 = false)
    (b49 : f 49 = true)
    (b51 : f 51 = true)
    (b61 : f 61 = true)
    (b64 : f 64 = false)
    (b65 : f 65 = true)
    (b67 : f 67 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b78 : f 78 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 235202681505938093380504814702440844530284376398260305451257995675357455319656 < 2^258 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 258, (235202681505938093380504814702440844530284376398260305451257995675357455319656 : Nat).testBit z.val → z.val=3 ∨ z.val=5 ∨ z.val=6 ∨ z.val=9 ∨ z.val=24 ∨ z.val=27 ∨ z.val=31 ∨ z.val=45 ∨ z.val=53 ∨ z.val=56 ∨ z.val=58 ∨ z.val=64 ∨ z.val=99 ∨ z.val=103 ∨ z.val=123 ∨ z.val=128 ∨ z.val=131 ∨ z.val=134 ∨ z.val=153 ∨ z.val=155 ∨ z.val=156 ∨ z.val=173 ∨ z.val=181 ∨ z.val=205 ∨ z.val=224 ∨ z.val=227 ∨ z.val=251 ∨ z.val=257 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b2,b3,b4,b12,b13,b15,b22,b26,b28,b29,b32,b49,b51,b61,b64,b65,b67,b76,b77,b78,b86,b90,b102,b112,b113,b125,b128] at ok
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have b67 : plus l z d 67 = false := by
    rw [plus,if_pos (by decide)]
    have eq : total l z d 67 = true ↔ (∃ i,(z i).2.val=2 ∧ (z i).1≠(z 0).1) := by
      rw [beforeF (p:=z) (d:=d) (t:=l) (by decide)]
      change assign z (slot 2 1) = true ↔ _
      rw [cell (p:=z) (by decide) (by decide)]
      simp [Seen,col,layer,pack]
    exact Bool.eq_false_iff.mpr (fun a => j15.mp (eq.mp a))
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
  exact block27 (plus l z d) result b1 b2 b3 b4 b12 b13 b15 b22 b26 b28 b29 b32 b49 b51 b61 b64 b65 b67 b76 b77 b78 b86 b90 b102 b112 b113 b125 b128
